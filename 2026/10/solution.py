#!/usr/bin/env pypy3

import math
from collections import deque
from heapq import heappop
from heapq import heappush

EXPECTED_PART_1 = 48384
EXPECTED_PART_2 = 21 * 16 * 34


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


def distances_from_shelter(labyrinth, shelters):
    for shelter in shelters:
        todo = deque([(shelter, 0, {shelter})])
        while todo:
            (x, y), path_len, seen = todo.popleft()
            yield (x, y), path_len
            for point in get_neighbours(x, y):
                if labyrinth[point] in ".S@" and point not in seen:
                    todo.append((point, path_len + 1, seen | {point}))


def solve_broadcast(labyrinth):
    shelters = {p for p, c in labyrinth.items() if c == "S"}
    distances = dict(distances_from_shelter(labyrinth, shelters))

    robots = tuple(p for p, c in labyrinth.items() if c == "@")
    robot_count = len(robots)
    todo = [(0, 0, robots)]
    seen = set()
    while todo:
        _, path_len, robots = heappop(todo)
        if all(robot in shelters for robot in robots):
            return path_len
        for i in range(4):
            new_robots = []
            for robot in robots:
                new_robot = get_neighbours(*robot)[i]
                new_robots.append(new_robot if labyrinth[new_robot] in ".S@" else robot)
            new_robots = tuple(new_robots)
            if new_robots not in seen:
                seen.add(new_robots)
                heappush(
                    todo,
                    (
                        path_len + sum(distances[p] for p in new_robots) / robot_count,
                        path_len + 1,
                        new_robots,
                    ),
                )

    assert False, "unreachable"


def part_2(labyrinths):
    return math.prod(solve_broadcast(labyrinth) for labyrinth in labyrinths)


def test_part_1():
    puzzle_input = read_input("input_test")
    assert part_1(puzzle_input) == EXPECTED_PART_1


def test_part_2():
    puzzle_input = read_input("input_test")
    assert part_2(puzzle_input) == EXPECTED_PART_2


def main():
    labyrinths = read_input("input")
    print(part_1(labyrinths))
    print(part_2(labyrinths))


if __name__ == "__main__":
    main()
