"""One-shot handles versus forkable descriptions, not copies of a live Python stack."""
from dataclasses import dataclass
from functools import cache


@dataclass(frozen=True)
class YieldPoint:
    index: int

    def advance(self, world):
        if self.index >= 2:
            return None
        return (self.index, world["tag"]), YieldPoint(self.index + 1)


def generate(world):
    point = YieldPoint(0)
    while (step := point.advance(world)) is not None:
        value, point = step
        yield value


class Handle:
    def __init__(self, point, generation):
        self.point = point
        self.generation = generation

    def resume(self, world, generation):
        if self.point is None or generation != self.generation:
            raise ValueError("unavailable opening")
        answer = self.point.advance(world)
        self.point = None
        return answer


def demo():
    world = {"tag": "red"}
    syntax = ("lookup", "tag")
    calls = []

    def live():
        calls.append("lookup")
        return world[syntax[1]]

    captured = (lambda value: lambda: value)(live())
    memo = cache(live)
    gen = generate(world)
    _, residual = YieldPoint(0).advance(world)
    handle = Handle(residual, 1)
    first = (live(), captured(), memo(), next(gen))
    world["tag"] = "blue"
    second = (live(), captured(), memo(), next(gen))
    assert first == ("red", "red", "red", (0, "red"))
    assert second == ("blue", "red", "red", (1, "blue"))
    assert len(calls) == 4 and next(gen, None) is None
    assert residual.advance({"tag":"green"})[0] == (1, "green")
    for generation in (2, 1, 1):
        try:
            result = handle.resume(world, generation)
        except ValueError:
            result = None
        yield generation, result


if __name__ == "__main__":
    print(list(demo()))
