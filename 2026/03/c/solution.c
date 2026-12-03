#ifndef __clang__
#define float int
#define double long
#define restrict
#endif

#define _GNU_SOURCE

#include <iso646.h>
#include <search.h>
#include <stddef.h>
#include <stdio.h>
#include <stdlib.h>

#define IF(cond, ...) ((cond) and ((__VA_ARGS__) __VA_OPT__(,) 0))

typedef unsigned long u64;

struct Tree {
    u64 x;
    u64 y;
};

int tree_compare(void const* l, void const* r) {
    struct Tree const* lhs = l;
    struct Tree const* rhs = r;
    return lhs->x == rhs->x
        ? lhs->y < rhs->y ? -1 : lhs->y == rhs->y ? 0 : 1
        : lhs->x < rhs->x ? -1 : 1;
}

void insert_char_if_tree(void** trees, char c, u64 y, u64 x) {
    struct Tree* node;
    IF(
        c == '#',
        node = calloc(1, sizeof *node),
        node->x = x,
        node->y = y,
        tsearch(node, trees, tree_compare)
    );
}

void read_char(void** trees, char const* line, u64 y, u64 x) {
    IF(
        *line,
        insert_char_if_tree(trees, *line, y, x),
        read_char(trees, line + 1, y, x + 1)
    );
}

void read_line(void** trees, char** line, size_t* n, FILE* input, u64 y) {
    IF(
        getline(line, n, input) > 0,
        read_char(trees, *line, y, 0),
        read_line(trees, line, n, input, y + 1)
    );
}

void* read_input(char const* filename) {
    FILE* input = fopen(filename, "r");
    char* line = nullptr;
    size_t n = {};
    void* trees = nullptr;
    read_line(&trees, &line, &n, input, 0);
    free(line);
    fclose(input);
    return trees;
}

struct Closure {
    void* const* trees;
    size_t count;
    struct Tree tree;
    typeof(bool(void* const*, struct Tree, struct Tree))* is_square;
};

void walk_inner(void const* node, VISIT which, void* closure) {
    struct Closure* data = closure;
    struct Tree* const* tree = node;
    IF(
        (which == leaf or which == postorder)
        and data->tree.x < (*tree)->x
        and data->tree.y < (*tree)->y
        and data->is_square(data->trees, data->tree, **tree),
        ++data->count
    );
}

void walk_outer(void const* node, VISIT which, void* closure) {
    struct Closure* data = closure;
    struct Tree* const* tree = node;
    IF(
        which == leaf or which == postorder,
        data->tree = **tree,
        twalk_r(*data->trees, walk_inner, closure)
    );
}

bool nonrotated(void* const* trees, struct Tree t1, struct Tree t2) {
    return
        t2.x - t1.x == t2.y - t1.y
        and tfind(&(struct Tree){t1.x, t2.y}, trees, tree_compare)
        and tfind(&(struct Tree){t2.x, t1.y}, trees, tree_compare);
}

bool rotated(void* const* trees, struct Tree t1, struct Tree t2) {
    u64 dx = t2.x - t1.x;
    u64 dy = t2.y - t1.y;
    return
        tfind(&(struct Tree){t2.x - dy, t2.y + dx}, trees, tree_compare)
        and tfind(&(struct Tree){t1.x - dy, t1.y + dx}, trees, tree_compare);
}

int main() {
    void* const trees = read_input("input");
    struct Closure closure = { .trees = (void* const*)&trees, .count = {}, .is_square = nonrotated };
    twalk_r(trees, walk_outer, &closure);
    u64 part_1 = closure.count;
    closure.is_square = rotated;
    twalk_r(trees, walk_outer, &closure);
    u64 part_2 = closure.count;
    printf("%lu\n%lu\n", part_1, part_2);
    tdestroy(trees, free);
}
