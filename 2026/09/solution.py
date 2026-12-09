#!/usr/bin/env python3

BASE_COSTS = {
    "|": 2,
    "-": 3,
    "F": 5,
    "7": 7,
    "L": 11,
    "J": 13,
    ".": 0,
    "#": 0,
}

LEFT = "left"
RIGHT = "right"
UP = "up"
DOWN = "down"

INVERSE_DIRECTION = {
    LEFT: RIGHT,
    RIGHT: LEFT,
    UP: DOWN,
    DOWN: UP,
}

CONNECTIONS = {
    "|": {UP, DOWN},
    "-": {LEFT, RIGHT},
    "F": {RIGHT, DOWN},
    "7": {LEFT, DOWN},
    "L": {UP, RIGHT},
    "J": {LEFT, UP},
}

INVERSE_CONNECTIONS = {
    tile: {INVERSE_DIRECTION[d] for d in connections}
    for tile, connections in CONNECTIONS.items()
}

TILE_BY_CONNECTIONS = {
    frozenset(connections): tile
    for tile, connections in CONNECTIONS.items()
}


def read_input(filename):
    with open(filename) as lines:
        return {
            (x, y): c
            for y, line in enumerate(lines)
            for x, c in enumerate(line.strip())
        }


def cost(mainboard):
    return sum(
        BASE_COSTS[tile] * (1 + y + 1000 * x)
        for (x, y), tile in mainboard.items()
    )


def get_neighbours(x, y):
    return [
        ((x - 1, y), LEFT),
        ((x + 1, y), RIGHT),
        ((x, y - 1), UP),
        ((x, y + 1), DOWN),
    ]


def get_connecting_tile(neighbours, allow_damaged):
    return TILE_BY_CONNECTIONS.get(
        frozenset(
            direction
            for direction, tile in neighbours.items()
            if (
                (allow_damaged and (tile == "." or direction in INVERSE_CONNECTIONS[tile]))
                or (tile != "." and direction in INVERSE_CONNECTIONS[tile])
            )
        ),
    )


def part_1(mainboard):
    todo = {point for point, tile in mainboard.items() if tile == "."}
    while True:
        changed = False
        new_todo = set()

        for x, y in todo:
            neighbours = {
                direction: mainboard[point]
                for point, direction in get_neighbours(x, y)
                if mainboard.get(point, "#") != "#"
            }
            tile = get_connecting_tile(neighbours, False) or get_connecting_tile(neighbours, True)
            if tile is None:
                new_todo.add((x, y))
            else:
                mainboard[x, y] = tile
                changed = True

        todo = new_todo
        if not changed:
            break

    return cost(mainboard)


def test_cost():
    mainboard = {
        (x, y): c
        for y, line in enumerate("F-7\n|#|\nL-J".splitlines())
        for x, c in enumerate(line.strip())
    }
    assert cost(mainboard) == 50104


def test_part_1():
    assert part_1(read_input("input_test_1")) == 290521
    assert part_1(read_input("input_test_2")) == 50104
    assert part_1(read_input("input_test_3")) == 1853455


def main():
    print(part_1(read_input("input")))


if __name__ == "__main__":
    main()
