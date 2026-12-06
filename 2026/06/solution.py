#!/usr/bin/env python3

from collections import defaultdict
from functools import reduce
from heapq import heappop
from heapq import heappush
from itertools import product

EXPECTED_PART_1 = 6
EXPECTED_PART_2 = "12,22"


def read_input(filename):
    with open(filename) as lines:
        connections = defaultdict(set)
        for line in lines:
            light, _, connected = line.partition("-")
            light = int(light)
            connected = list(map(int, connected.split(",")))
            connections[light].update(connected)
            for other in connected:
                connections[other].add(light)
        return connections


def distances_to(grid, light, distances=None):
    if distances is None:
        distances = defaultdict(lambda: float("inf"))
    todo = [(0, light)]
    while todo:
        distance, light = heappop(todo)
        if distances[light] < distance:
            continue
        distances[light] = distance
        for next_light in grid[light]:
            if distances[next_light] > distance + 1:
                distances[next_light] = distance + 1
                heappush(todo, (distance + 1, next_light))
    return distances


def part_1(grid):
    min_distance_to_any_corner = reduce(
        lambda distances, corner: distances_to(grid, corner, distances),
        [light for light, connections in grid.items() if len(connections) == 2],
        initial=None,
    )
    return max(grid, key=min_distance_to_any_corner.get)


def part_2(grid, *, anchors={1: (47, 30), 2: (29, 59), 3: (56, 35)}, target=2026):
    corners = sorted(light for light, connections in grid.items() if len(connections) == 2)
    distance_to_corner = {corner: distances_to(grid, corner) for corner in corners}

    def part_2_impl(*, top_left, flip):
        bottom_right = max(corners, key=distance_to_corner[top_left].get)
        top_right, bottom_left = sorted(set(corners) - {top_left, bottom_right}, reverse=flip)
        other_corner_by_direction = {"x": bottom_left, "y": top_right}

        def compute_delta(direction, from_, to):
            other_corner = other_corner_by_direction[direction]
            return (
                (distance_to_corner[top_left][to] + distance_to_corner[other_corner][to])
                - (distance_to_corner[top_left][from_] + distance_to_corner[other_corner][from_])
            ) // 2

        positions = {}
        todo = [(0, 0, top_left)]
        while todo:
            x, y, light = todo.pop()
            positions[light] = x, y
            for next_light in grid[light]:
                if next_light not in positions:
                    dx = compute_delta("x", light, next_light)
                    dy = compute_delta("y", light, next_light)
                    todo.append((x + dx, y + dy, next_light))

        displacements = {
            (base[0] - positions[light][0], base[1] - positions[light][1])
            for light, base in anchors.items()
        }
        if len(displacements) == 1:
            tx, ty = positions[target]
            dx, dy = next(iter(displacements))
            return f"{tx + dx},{ty + dy}"
        else:
            return None

    for top_left, flip in product(corners, [True, False]):
        point = part_2_impl(top_left=top_left, flip=flip)
        if point is not None:
            return point

    assert False, "unreachable: no solution"


def test_part_1():
    puzzle_input = read_input("input_test")
    assert part_1(puzzle_input) == EXPECTED_PART_1


def test_part_2():
    puzzle_input = read_input("input_test")
    assert part_2(
        puzzle_input,
        anchors={1: (11, 20), 2: (10, 22), 3: (12, 20)},
        target=7,
    ) == EXPECTED_PART_2


def main():
    grid = read_input("input")
    print(part_1(grid))
    print(part_2(grid))


if __name__ == "__main__":
    main()
