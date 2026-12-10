#!/usr/bin/env python3

import math
from collections import deque

EXPECTED_PART_1 = 48384


def read_input(filename):
    with open(filename) as lines:
        return [
            {
                (x, y): c
                for y, line in enumerate(chunk.strip().splitlines())
                for x, c in enumerate(line.strip())
            }
            for chunk in lines.read().strip().split("\n\n")
        ]


def get_neighbours(x, y):
    return [
        (x - 1, y),
        (x + 1, y),
        (x, y - 1),
        (x, y + 1),
    ]


def find_path_length_sum(labyrinth):
    path_length_sum = 0
    robots = {p for p, c in labyrinth.items() if c == "@"}
    for robot in robots:
        todo = deque([(robot, 0, {robot})])
        while todo:
            robot, path_len, seen = todo.popleft()
            if labyrinth[robot] == "S":
                path_length_sum += path_len
                break
            for neighbour in get_neighbours(*robot):
                if labyrinth[neighbour] in ".S" and neighbour not in seen:
                    todo.append((neighbour, path_len + 1, seen | {neighbour}))
    return path_length_sum


def part_1(labyrinths):
    return math.prod(find_path_length_sum(labyrinth) for labyrinth in labyrinths)


def test_part_1():
    puzzle_input = read_input("input_test")
    assert part_1(puzzle_input) == EXPECTED_PART_1


def main():
    labyrinths = read_input("input")
    print(part_1(labyrinths))


if __name__ == "__main__":
    main()
