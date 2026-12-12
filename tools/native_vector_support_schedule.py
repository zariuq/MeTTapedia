"""Losslessly encode scoped Vector syntax as ordered constructor incidences."""
from collections import defaultdict
from functools import cache
from hashlib import sha256
from types import SimpleNamespace
import re

class Forest:
    def __init__(self):
        self.names, self.nodes = {}, []

    def intern(self, op, children):
        key = (op, children)
        if key not in self.names:
            self.names[key] = len(self.nodes)
            self.nodes.append(key)
        return self.names[key]


def build_model(table, scope_fields):
    terms={n:(int(t.rsplit(' ',1)[1]),op,children) for n,(t,op,children) in table.items()
           if t.startswith('Tower.Tm ')}
    forest=Forest()
    @cache
    def support(name, *, first=False):
        n,op,children=terms[name]
        if op.endswith('.var'):
            index,=map(int,children)
            assert 0<=index<n,(name,n,index)
            return (index,)
        slots=[]
        for offset,child in zip(scope_fields(op),children,strict=True):
            if isinstance(offset,int):
                assert terms[child][0]==n+offset,(name,child)
                for i in support(child,first=first):
                    if i>=offset:
                        slots.append(i-offset)
        return tuple(dict.fromkeys(slots)) if first else tuple(sorted(set(slots)))

    @cache
    def term_image(name, finite_map):
        n,op,children=terms[name]
        assert len(finite_map)==n
        if op.endswith('.var'):
            i,=map(int,children)
            changed=finite_map[i]
            assert changed is not None, (name,i)
            return forest.intern(op,(str(changed),))
        out=[]
        for offset,child in zip(scope_fields(op),children,strict=True):
            if isinstance(offset,int):
                lifted=tuple(range(offset))+tuple(None if i is None else i+offset for i in finite_map)
                out.append(term_image(child,lifted))
            else:
                out.append(child)
        return forest.intern(op,tuple(out))

    @cache
    def rename_node(idx,embedding):
        op,ch=forest.nodes[idx]
        if op.endswith('.var'):
            i,=map(int,ch)
            return forest.intern(op,(str(embedding[i]),))
        result=[]
        for offset,c in zip(scope_fields(op),ch,strict=True):
            if isinstance(offset,int):
                lifted=tuple(range(offset))+tuple(i+offset for i in embedding)
                result.append(rename_node(c,lifted))
            else:
                result.append(c)
        return forest.intern(op,tuple(result))

    def embedding(name, first, kind):
        original=terms[name][0]
        if kind=='width':
            return tuple(range(max(support(name),default=-1)+1))
        if kind=='translation':
            live=support(name)
            return tuple(range(min(live),max(live)+1)) if live else ()
        return support(name,first=first)

    def build_groups(kind,originals):
        groups=defaultdict(list)
        for name in terms:
            e=embedding(name,kind=='first-use',kind)
            index={v:i for i,v in enumerate(e)}
            canonical=term_image(name,tuple(index.get(i) for i in range(terms[name][0])))
            assert rename_node(canonical,e)==originals[name],name
            groups[(len(e),canonical)].append((name,e,originals[name]))
        return groups
    orig={n:term_image(n,tuple(range(t[0]))) for n,t in terms.items()}
    return SimpleNamespace(table=table, terms=terms, scope_fields=scope_fields,
        forest=forest, orig=orig, build_groups=build_groups, rename_node=rename_node)


def declaration_table(source, syntax):
    SCHEDULE_HEADER,SCHEDULE_GROUP,SCHEDULE_SLOT,SCHEDULE_CHUNK,SYNTAX_ROW=syntax
    offset=source.index('register_tower_syntax_schedule ')
    header=source[:offset]
    body=source[offset:]
    start=SCHEDULE_HEADER.match(body)
    assert start is not None
    total,end=int(start[1]),start.end()
    reserved={}
    while m:=SCHEDULE_GROUP.match(body,end):
        for field in m[3].split(','):
            a=SCHEDULE_SLOT.fullmatch(field.strip())
            assert a is not None
            i=int(a[1])
            assert i<total and i not in reserved
            reserved[i]=(a[2],m[1],int(m[2]),int(a[3]))
        end=m.end()
        if body.startswith('\n]\n\n',end):
            end+=4
            break
        assert body.startswith(',\n',end)
        end+=2
    schedule=body[:end]
    blocks,ordinary,row_offset=[],{},0
    while m:=SCHEDULE_CHUNK.match(body,end):
        start,count,text=m.groups()
        physical=tuple(line.removesuffix(',') for line in text.splitlines())
        width=int(count) if count else len(physical)
        assert start is None or int(start)==row_offset
        positions=[i for i in range(row_offset,row_offset+width) if i not in reserved]
        assert len(positions)==len(physical)
        lines=[]
        for i,line in zip(positions,physical,strict=True):
            row=SYNTAX_ROW.fullmatch(line)
            assert row is not None,line
            n=row[1]
            assert n not in ordinary
            ordinary[n]=(i,line)
            lines.append((i,n,line))
        blocks.append((row_offset,width,start is not None,lines))
        row_offset+=width
        end=m.end()
    assert row_offset==total and body[end:].startswith('end ')
    return header,schedule,blocks,ordinary,body[end:],reserved,total


def residual_proposal(source, v, syntax, *, mode='support', minimum=4):
    """Resolve the placement before elaboration, preserving the original row edges."""
    heading,schedule,blocks,ordinary,footer,reserved,total=declaration_table(source,syntax)
    positions={n:i for n,(i,_) in ordinary.items()}
    positions.update((n,i) for i,(n,_,_,_) in reserved.items())
    groups=v.build_groups(mode,v.orig)
    rows={}
    by_ctor={}
    for (width,idx),sites in groups.items():
        if len({o for _,_,o in sites})<2:
            continue
        applications=[]
        for n,placement,_ in sites:
            if n not in ordinary:
                continue
            site,line=ordinary[n]
            annotation,constructor,children=v.table[n]
            short=constructor.rsplit('.',1)[1]
            if short not in {'pi','sigma','id','lam','app','pair','fst','snd','refl','head'}:
                continue
            if not all(c in positions and positions[c]<site for c in children):
                continue
            ambient=v.terms[n][0]
            if line!=f'  {n} : {ambient} := {" ".join((constructor,*children))}':
                continue
            # Independently recover the original child shape from the packed
            # parent's positions and the binder offset of that constructor field.
            op,packed_children=v.forest.nodes[idx]
            assert op==constructor
            for offset,packed,original in zip(v.scope_fields(op),packed_children,children,strict=True):
                if isinstance(offset,int):
                    lifted=tuple(range(offset))+tuple(p+offset for p in placement)
                    assert v.rename_node(packed,lifted)==v.orig[original]
                    assert v.terms[original][0]==ambient+offset
                else:
                    assert packed==original
            ref=','.join(str(positions[c]) for c in children)
            record=f'{site}:{n.removeprefix("syntax_")}@{ambient}={ref}'
            if len(record)+2<len(line):
                applications.append((site,n,short,record))
        if len(applications)<minimum:
            continue
        for site,n,short,record in applications:
            assert site not in rows
            rows[site]=n
            by_ctor.setdefault(short,[]).append((site,record))
    if not rows:
        raise ValueError('no residual orbit met the cost filter')
    packed=[]
    for ctor,records in sorted(by_ctor.items()):
        records=[item for _,item in sorted(records)]
        for k in range(0,len(records),16):
            packed.append(f'  {ctor} "{";".join(records[k:k+16])}"')
    command='register_tower_residual_aliases towerRows [\n'+',\n'.join(packed)+'\n]\n\n'
    out=[heading,schedule,command]
    consumed=[]
    for start,width,_,physical in blocks:
        ordinary_rows=[]
        for i,n,line in physical:
            if i in rows:
                assert rows[i]==n
                consumed.append(i)
            else:
                ordinary_rows.append(line)
        out.extend((f'declare_tower_syntax_from towerRows at {start} take {width} [\n',
                    ',\n'.join(ordinary_rows)+'\n' if ordinary_rows else '',']\n\n'))
    assert consumed==sorted(rows)
    out.append(footer)
    converted=''.join(out)
    assert expand_residual(converted,syntax)==source,'residual source did not round-trip'
    return converted,dict(mode='residual-'+mode,total=total,originalScheduled=len(reserved),
        packedSupportAliases=len(rows),linesBefore=source.count('\n'),linesAfter=converted.count('\n'),
        bytesBefore=len(source.encode()),bytesAfter=len(converted.encode()),
        oldSha256=sha256(source.encode()).hexdigest(),newSha256=sha256(converted.encode()).hexdigest(),
        constructors={ctor:len(records) for ctor,records in by_ctor.items()})


RESIDUAL=r'register_tower_residual_aliases towerRows \[\n([^\]]+)\]\n\n'

RESIDUAL_GROUP=re.compile(r'  (pi|sigma|id|lam|app|pair|fst|snd|refl|head) "([^"]+)"')

NUMBER=r'(?:0|[1-9][0-9]*)'

RESIDUAL_RECORD=re.compile(rf'({NUMBER}):([a-f0-9]{{20}})@({NUMBER})=({NUMBER}(?:,{NUMBER})*)')

FIELDS=dict(pi=2,sigma=2,id=3,lam=1,app=2,pair=2,fst=1,snd=1,refl=1,head=1)

NAME_PREFIX='Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.'


def expand_residual(source, syntax):
    _,SCHEDULE_GROUP,SCHEDULE_SLOT,SCHEDULE_CHUNK,SYNTAX_ROW=syntax
    registration=re.search(RESIDUAL,source)
    if not registration:
        raise ValueError('missing residual registration')
    records={}
    open_rows=registration.group(1).splitlines()
    for i,line in enumerate(open_rows):
        if line.endswith(',')!=(i+1<len(open_rows)):
            raise ValueError('invalid residual group separator')
        group=RESIDUAL_GROUP.fullmatch(line.removesuffix(','))
        if not group:
            raise ValueError('invalid residual constructor')
        for field in group[2].split(';'):
            m=RESIDUAL_RECORD.fullmatch(field)
            if not m:
                raise ValueError('invalid residual record')
            pos,name,scope,references=m.groups()
            pos=int(pos)
            children=list(map(int,references.split(',')))
            if pos in records or len(children)!=FIELDS[group[1]] or any(c>=pos for c in children):
                raise ValueError('invalid duplicate or forward residual reference')
            records[pos]=(group[1],'syntax_'+name,scope,children)
    legacy_inventory=source[:registration.start()]
    reserved={}
    for raw in re.finditer(SCHEDULE_GROUP,legacy_inventory):
        for field in raw[3].split(','):
            m=SCHEDULE_SLOT.fullmatch(field.strip())
            if not m or int(m[1]) in reserved:
                raise ValueError('invalid legacy width alias')
            reserved[int(m[1])]=m[2]
    if reserved.keys() & records.keys():
        raise ValueError('residual aliases overlap width aliases')
    out=[legacy_inventory]
    seen=[]
    end=registration.end()
    while m:=SCHEDULE_CHUNK.match(source,end):
        start,count,text=m.groups()
        if start is None or int(start)!=len(seen):
            raise ValueError('residual chunks must follow the declaration order')
        width=int(count)
        actual=list(iter(line.removesuffix(',') for line in text.splitlines()))
        cursor=0
        emitted=[]
        has_width_alias=False
        for i in range(len(seen),len(seen)+width):
            if i in reserved:
                has_width_alias=True
                label=reserved.pop(i)
            else:
                if i in records:
                    op,label,arity,children=records.pop(i)
                    row=f'  {label} : {arity} := {" ".join((NAME_PREFIX+op,*[seen[j] for j in children]))}'
                else:
                    row=actual[cursor]
                    cursor+=1
                    match=SYNTAX_ROW.fullmatch(row)
                    if not match:
                        raise ValueError('invalid ordinary row')
                    label=match[1]
                emitted.append(row)
            seen.append(label)
        if cursor!=len(actual):
            raise ValueError('unexpected ordinary rows')
        cmd=f'declare_tower_syntax_from towerRows at {start} take {width} [' if has_width_alias else 'declare_tower_syntax ['
        out.extend((cmd+'\n',',\n'.join(emitted)+'\n' if emitted else '',']\n\n'))
        end=m.end()
    if reserved or records or not source[end:].startswith('end '):
        raise ValueError('incomplete residual schedule')
    out.append(source[end:])
    return ''.join(out)
