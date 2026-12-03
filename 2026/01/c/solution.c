#ifndef __clang__
#define float int
#define double long
#define restrict
#endif

#define _POSIX_C_SOURCE 200809L

#include <iso646.h>
#include <limits.h>
#include <stddef.h>
#include <stdio.h>
#include <stdlib.h>

#define IF(cond, ...) ((cond) and ((__VA_ARGS__) __VA_OPT__(,) 0))

unsigned long typedef u64;

struct Tree {
    u64 value;
    u64 id_product;
    u64 count;
    void* left;
    void* right;
};

struct Tree* tree_new() {
    struct Tree* tree = calloc(1, sizeof(struct Tree));
    *tree = (struct Tree) {
        .value = ULONG_MAX,
        .id_product = 1,
        .count = 0,
        .left = nullptr,
        .right = nullptr,
    };
    return tree;
}

void tree_free(struct Tree* tree) {
    IF(tree->left, tree_free(tree->left));
    IF(tree->right, tree_free(tree->right));
    free(tree);
}

void tree_insert(struct Tree* tree, u64 value, u64 id) {
    tree->value == ULONG_MAX or tree->value == value
        ? (void)(tree->value = value, ++tree->count, tree->id_product *= id)
        : value < tree->value
        ? tree_insert(tree->left ? tree->left : (tree->left = tree_new()), value, id)
        : tree_insert(tree->right ? tree->right : (tree->right = tree_new()), value, id);
}

void tree_invert(struct Tree* tree) {
    struct Tree* left = tree->left;
    tree->left = tree->right;
    tree->right = left;
    IF(tree->left, tree_invert(tree->left));
    IF(tree->right, tree_invert(tree->right));
}

void tree_for_each(struct Tree* tree, typeof(void(void*, struct Tree*)) f, void* user_data) {
    IF(tree->left, tree_for_each(tree->left, f, user_data));
    IF(tree->value != ULONG_MAX, f(user_data, tree));
    IF(tree->right, tree_for_each(tree->right, f, user_data));
}

void read_line(struct Tree* ids, char** line, size_t* n, FILE* input) {
    IF(
        getline(line, n, input) > 0,
        tree_insert(ids, (strtoul)(*line, nullptr, 10), 1),
        read_line(ids, line, n, input)
    );
}

struct Tree* read_input(struct Tree* ids) {
    FILE* input = fopen("input", "r");
    char* line = nullptr;
    size_t n = {};
    read_line(ids, &line, &n, input);
    free(line);
    fclose(input);
    return ids;
}

void insert_count(void* counts, struct Tree* tree) {
    tree_insert(counts, tree->count, tree->value);
}

struct Data {
    u64 id_product;
    size_t count;
    size_t n;
};

void multiply(void* user_data, struct Tree* tree) {
    struct Data* data = user_data;
    IF(
        data->count < data->n,
        data->id_product *= tree->id_product,
        data->count += tree->count
    );
}

u64 multiply_first_n_ids(struct Tree* tree, size_t n) {
    struct Data data = {1, 0, n};
    tree_for_each(tree, multiply, &data);
    return data.id_product;
}

int main() {
    struct Tree* ids = tree_new();
    read_input(ids);
    struct Tree* counts = tree_new();
    tree_for_each(ids, insert_count, counts);

    u64 part_2 = multiply_first_n_ids(counts, 3);
    tree_invert(counts);
    u64 part_1 = multiply_first_n_ids(counts, 3);
    printf("%lu\n%lu\n", part_1, part_2);

    tree_free(counts);
    tree_free(ids);
}
