#!/usr/bin/env python3

WAYPOINTS = "roygbv"


def read_input(filename):
    with open(filename) as lines:
        return lines.read().strip()


def part_1(program):
    position = 0
    for next_waypoint in program:
        position += (WAYPOINTS * 2)[position % len(WAYPOINTS) + 1:].index(next_waypoint) + 1
    return position


def test_part_1():
    assert part_1("obbvb") == 16
    assert part_1("roygbv") == 11
    assert part_1("vbgyor") == 30
    assert part_1("vvvvvv") == 35


def main():
    program = read_input("input")
    print(part_1(program))


if __name__ == "__main__":
    main()
