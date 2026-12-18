// A report can be interpreted by any of three readers. Count the
// reports covered by a proposed team, not successful (report, reader)
// pairs. Compare live indexes over the same authoritative occurrence list.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <memory_resource>
#include <stdexcept>
#include <string>
#include <vector>

using Id = std::uint8_t;
using Count = std::uint32_t;
using Row = std::array<Id, 3>;
using Word = std::uint64_t;
using std::size_t;

template<class T>
using Vec = std::pmr::vector<T>;

// Counts requested heap storage, including sources and transient resize
// peaks. The harness measures instructions in fresh processes separately.
struct Meter : std::pmr::memory_resource {
    size_t live = 0, peak = 0;
    void *do_allocate(size_t size, size_t align) override {
        auto *p = std::pmr::new_delete_resource()->allocate(size, align);
        live += size;
        peak = std::max(live, peak);
        return p;
    }
    void do_deallocate(void *ptr, size_t size, size_t align) override {
        live -= size;
        std::pmr::new_delete_resource()->deallocate(ptr, size, align);
    }
    bool do_is_equal(const memory_resource &other) const noexcept override {
        return this == &other;
    }
};

struct Random {
    Word state;
    Count sample(Count bound) {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        return Count((Word(Count(state)) * bound) >> 32);
    }
    Row distinct(Count size) {
        Id a = sample(size), b, c;
        do b = sample(size); while (b == a);
        do c = sample(size); while (c == a || c == b);
        return {a, b, c};
    }
};

struct Query {
    Row ids;
    Count width;
    bool operator==(const Query &) const = default;
};

struct Panel {
    Count rows, readers, queries, updatePeriod, widePeriod, repeats;
    Word seed;
    bool recurring;
};

bool has(Row row, Id x) {
    return (row[0] == x) | (row[1] == x) | (row[2] == x);
}

struct Scan {
    const Vec<Row> &rows;
    Scan(const Panel &, const Vec<Row> &r) : rows(r) {}
    void edit(Count, Row) {}
    Count count(Query query) const {
        auto [a,b,c] = query.ids;
        Count n = 0;
        if (query.width == 2) {
            for (Row r : rows) n += has(r,a) | has(r,b);
        } else {
            for (Row r : rows) n += has(r,a) | has(r,b) | has(r,c);
        }
        return n;
    }
};

// Each reader is a bucket of report IDs. The two-way join counts the
// smaller bucket only where it has no partner in the other bucket.
// Back-pointers make a replacement constant time without tombstones.
struct Index : Scan {
    Vec<Vec<Count>> buckets;
    Vec<std::array<Count, 3>> position;
    Index(const Panel &p, const Vec<Row> &r) :
        Scan(p,r), buckets(p.readers), position(r.size()) {
        for (auto &v : buckets) v.reserve(3 * p.rows / p.readers);
        for (Count i = 0; i < p.rows; ++i) insert(i,r[i]);
    }
    void insert(Count i, Row r) {
        for (Count j = 0; j < 3; ++j) {
            auto &v = buckets[r[j]];
            position[i][j] = v.size();
            v.push_back(i);
        }
    }
    void edit(Count i, Row next) {
        for (Count j = 0; j < 3; ++j) {
            Id x = rows[i][j];
            auto &v = buckets[x];
            Count back = v.back(), k = position[i][j];
            v[k] = back;
            v.pop_back();
            Row r = rows[back];
            position[back][r[0] == x ? 0 : r[1] == x ? 1 : 2] = k;
        }
        insert(i,next);
    }
    Count count(Query query) const {
        auto [a,b,c] = query.ids;
        if (buckets[a].size() < buckets[b].size()) std::swap(a,b);
        Count n = buckets[a].size();
        for (Count i : buckets[b]) n += !has(rows[i],a);
        if (query.width == 3)
            for (Count i : buckets[c]) n += !(has(rows[i],a) | has(rows[i],b));
        return n;
    }
};

// A separator table packed in 64-bit words. Duplicate reports occupy
// different bits. OR implements existence at the separator; popcount
// counts surviving witnesses on the report side.
struct Packed : Scan {
    size_t words;
    Vec<Word> postings;
    Packed(const Panel &p, const Vec<Row> &r, bool defer=false) :
        Scan(p,r), words((r.size()+63)/64) {
        if (!defer) build(p);
    }
    void build(const Panel &p) {
        postings.resize(words * p.readers);
        for (Count i = 0; i < p.rows; ++i) flip(i,rows[i]);
    }
    void flip(Count i, Row r) {
        for (Id x : r) postings[x*words + i/64] ^= Word(1) << (i%64);
    }
    void edit(Count i, Row next) {
        flip(i,rows[i]);
        flip(i,next);
    }
    Count count(Query query) const {
        auto [a,b,c] = query.ids;
        auto *a0 = postings.data()+a*words;
        auto *b0 = postings.data()+b*words;
        auto *c0 = postings.data()+c*words;
        Count n = 0;
        if (query.width == 2) {
            for (size_t j = 0; j < words; ++j) n += std::popcount(a0[j] | b0[j]);
        } else {
            for (size_t j = 0; j < words; ++j) n += std::popcount(a0[j] | b0[j] | c0[j]);
        }
        return n;
    }
};

// Memoization over an indexed plan. Cache distinct queries; only
// updating a relevant reader invalidates an entry.
struct Memo : Packed {
    struct Slot { Query query; Count result, epoch; };
    Vec<Slot> slots;
    Vec<Count> revision;
    Count epoch = 0;
    Memo(const Panel &p, const Vec<Row> &r) :
        Packed(p,r), slots(4096), revision(p.readers) {}
    void edit(Count i, Row next) {
        Packed::edit(i,next);
        ++epoch;
        for (auto v : {rows[i],next}) for (Id x : v) revision[x] = epoch;
    }
    Count count(Query q) {
        auto [a,b,c] = q.ids;
        auto &slot = slots[((a*257u+b)*257u+c) % slots.size()];
        if (slot.query != q || slot.epoch < std::max(revision[a],revision[b]) ||
            (q.width == 3 && slot.epoch < revision[c]))
            slot = Slot{q, Packed::count(q), epoch};
        return slot.result;
    }
};

struct PairCounts : Scan {
    Vec<Count> singles, pairs;
    static size_t key(Id a, Id b) {
        if (a < b) std::swap(a,b);
        return (unsigned(a) * (a-1))/2 + b;
    }
    PairCounts(const Panel &p, const Vec<Row> &r) :
        Scan(p,r), singles(p.readers), pairs(p.readers*(p.readers-1)/2) {
        for (Row row : r) adjust(row,1);
    }
    void adjust(Row r, int delta) {
        for (Id x : r) singles[x] += delta;
        pairs[key(r[0],r[1])] += delta;
        pairs[key(r[0],r[2])] += delta;
        pairs[key(r[1],r[2])] += delta;
    }
    void edit(Count i, Row next) {
        adjust(rows[i],-1);
        adjust(next,1);
    }
    Count tripleAnswer(Row ids, Count abc) const {
        auto [a,b,c] = ids;
        return singles[a]+singles[b]+singles[c]+abc
             - pairs[key(a,b)]-pairs[key(a,c)]-pairs[key(b,c)];
    }
    Count count(Query q) const {
        if (q.width > 2) return Scan::count(q);
        auto [a,b,c] = q.ids;
        return singles[a]+singles[b]-pairs[key(a,b)];
    }
};

// The dense baseline covers every triple. Its last coordinate indexes
// slabs of size choose(c, 2). IDs within a row need not be sorted.
struct Triples : PairCounts {
    Vec<Count> triples;
    static size_t choose3(Count c) {
        return c*(c-1)*(c-2)/6;
    }
    static size_t rank(Row r) {
        auto [a,b,c] = r;
        if (b > c) std::swap(b,c);
        if (a > c) std::swap(a,c);
        return choose3(c) + key(a,b);
    }
    Triples(const Panel &p, const Vec<Row> &r) :
        PairCounts(p,r), triples(choose3(p.readers)) {
        for (Row row : r) ++triples[rank(row)];
    }
    void edit(Count i, Row next) {
        --triples[rank(rows[i])];
        ++triples[rank(next)];
        PairCounts::edit(i,next);
    }
    Count count(Query q) const {
        if (q.width == 2) return PairCounts::count(q);
        return tripleAnswer(q.ids,triples[rank(q.ids)]);
    }
};

// Retain the actual occurrences. A wider observer can cause expansion
// at its first demand. Pay for that construction and every later update.
struct Adaptive : PairCounts {
    Panel panel;
    Packed wide;
    Adaptive(const Panel &p, const Vec<Row> &r) : PairCounts(p,r), panel(p), wide(p,r,true) {}
    void edit(Count i, Row next) {
        PairCounts::edit(i,next);
        if (!wide.postings.empty()) wide.edit(i,next);
    }
    Count count(Query q) {
        if (q.width == 2) return PairCounts::count(q);
        if (wide.postings.empty()) wide.build(panel);
        return wide.count(q);
    }
};

// Infer a recurring reader from the first two wide questions. Store
// counts only for triples containing it. Any miss promotes to the packed
// occurrence index from the current source, not a stale copy of the input.
struct Slice : Adaptive {
    Vec<Count> slab;
    Id pivot{};
    Row prior{};
    bool asked = false;
    Slice(const Panel &p, const Vec<Row> &r) : Adaptive(p,r) {}
    size_t cell(Row r) const {
        auto [a,b,c] = r;
        return a == pivot ? key(b,c) : b == pivot ? key(a,c) : key(a,b);
    }
    void edit(Count i, Row next) {
        if (!slab.empty()) {
            if (has(rows[i],pivot)) --slab[cell(rows[i])];
            if (has(next,pivot)) ++slab[cell(next)];
        }
        Adaptive::edit(i,next);
    }
    Count count(Query q) {
        if (q.width == 2 || !wide.postings.empty()) return Adaptive::count(q);
        if (!asked) {
            prior = q.ids;
            asked = true;
            return Scan::count(q);
        }
        if (slab.empty()) {
            for (Id x : prior) {
                if (!has(q.ids,x)) continue;
                pivot = x;
                slab.resize(pairs.size());
                for (Row r : rows)
                    if (has(r,pivot)) ++slab[cell(r)];
                break;
            }
        }
        if (slab.empty() || !has(q.ids,pivot)) {
            Vec<Count>(slab.get_allocator()).swap(slab);
            return Adaptive::count(q);
        }
        return tripleAnswer(q.ids,slab[cell(q.ids)]);
    }
};

Query question(Random &rng, Count alphabet, bool wide, bool recurring) {
    Row r = rng.distinct(alphabet);
    if (wide && recurring && !has(r,Id(alphabet/2))) r[0] = Id(alphabet/2);
    if (!wide) r[2] = 0;
    if (r[0] > r[1]) std::swap(r[0],r[1]);
    if (wide) {
        if (r[1] > r[2]) std::swap(r[1],r[2]);
        if (r[0] > r[1]) std::swap(r[0],r[1]);
    }
    return {r, wide ? 3u : 2u};
}

template<class Plan>
Word execute(const Panel &p, bool verify) {
    Random rng{p.seed};
    Vec<Row> rows(p.rows);
    for (auto &row : rows) row = rng.distinct(p.readers);
    Plan plan(p,rows);
    if (p.queries == 0) return plan.count({{0,1,0},2});
    Scan oracle(p,rows);
    Word digest = 0;
    Query q{};
    for (Count i = 0; i < p.queries; ++i) {
        if (p.updatePeriod && (i+1) % p.updatePeriod == 0) {
            Count slot = rng.sample(p.rows);
            Row next = rng.distinct(p.readers);
            plan.edit(slot,next);
            rows[slot] = next;
        }
        if (i % p.repeats == 0)
            q = question(rng, p.readers, p.widePeriod && (i+1) % p.widePeriod == 0,
                         p.recurring);
        Count n = plan.count(q);
        if (verify && n != oracle.count(q)) throw std::logic_error("wrong count");
        digest = (digest ^ n) * 1099511628211ULL;
    }
    return digest;
}

int main(int argc, char **argv) {
    if (argc != 9 && !(argc == 10 && std::string(argv[9]) == "recurring")) {
        std::cerr << "method rows readers queries edit-period wide-period repeat seed [recurring]\n";
        return 2;
    }
    const std::string name = argv[1];
    auto number = [argv](int i) -> Count {
        size_t used;
        auto n = std::stoul(argv[i], &used);
        if (n > 100000000 || argv[i][used] != 0) throw std::invalid_argument("out of range");
        return n;
    };
    Panel p{number(2),number(3),number(4),number(5),number(6),number(7),number(8),argc == 10};
    if (!p.rows || p.readers < 3 || p.readers > 256 || !p.repeats || !p.seed) return 2;

    Meter meter;
    auto *old = std::pmr::set_default_resource(&meter);
    Word hash;
    if (name == "check") {
        hash = execute<Scan>(p,false);
        for (auto v : {execute<Index>(p,true), execute<Packed>(p,true),
                       execute<Memo>(p,true), execute<PairCounts>(p,true),
                       execute<Triples>(p,true), execute<Adaptive>(p,true),
                       execute<Slice>(p,true)})
            if (v != hash) return 1;
    } else if (name == "scan") hash = execute<Scan>(p,false);
    else if (name == "index") hash = execute<Index>(p,false);
    else if (name == "packed") hash = execute<Packed>(p,false);
    else if (name == "memo") hash = execute<Memo>(p,false);
    else if (name == "pairs") hash = execute<PairCounts>(p,false);
    else if (name == "triples") hash = execute<Triples>(p,false);
    else if (name == "slice") hash = execute<Slice>(p,false);
    else if (name == "adaptive") hash = execute<Adaptive>(p,false);
    else return 2;
    std::pmr::set_default_resource(old);
    if (meter.live) return 1;
    std::cout << hash << " " << meter.peak << "\n";
}
