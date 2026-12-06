#!/usr/bin/env python3

from collections import defaultdict
from functools import reduce
from heapq import heappop
from heapq import heappush

EXPECTED_PART_1 = 6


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


def test_part_1():
    puzzle_input = read_input("input_test")
    assert part_1(puzzle_input) == EXPECTED_PART_1


def main():
    grid = read_input("input")
    print(part_1(grid))


if __name__ == "__main__":
    main()
