#!/usr/bin/env python3

from collections import Counter
from itertools import permutations

WAYPOINTS = {waypoint: index for index, waypoint in enumerate("roygbv")}
COUNT = len(WAYPOINTS)


def read_input(filename):
    with open(filename) as lines:
        return lines.read().strip()


def part_1(program):
    position = 0
    for next_waypoint in program:
        step = (WAYPOINTS[next_waypoint] - position % COUNT) % COUNT
        position += COUNT if step == 0 else step
    return position


def part_2(program):
    return max(
        part_1("".join(count * waypoint for count, waypoint in permutation))
        for permutation in permutations(Counter(program).items())
    )


def test_part_1():
    assert part_1("obbvb") == 16
    assert part_1("roygbv") == 11
    assert part_1("vbgyor") == 30
    assert part_1("vvvvvv") == 35


def test_part_2():
    assert part_2("rybryb") == 32
    assert part_2("vrvbvg") == 33
    assert part_2("groovyyoyo") == 55
    assert part_2("roygbvroygbvroygbv") == 103


def main():
    program = read_input("input")
    print(part_1(program))
    print(part_2(program))


if __name__ == "__main__":
    main()
