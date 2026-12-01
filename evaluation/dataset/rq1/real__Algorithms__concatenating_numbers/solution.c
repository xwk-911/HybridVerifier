#include "array2_def.h"
/*@ Extern Coq
      (concat : {A} -> list (list A) -> list A)
      (DecimalRowValues : list (list Z) -> list Z -> list Z)
      (sum : list Z -> Z)
      (Forall : {A} -> (A -> Prop) -> list A -> Prop)
      (map : {A B} -> (A -> B) -> list A -> list B)
      (eq : {A} -> A -> A -> Prop)
      (Z::le : Z -> Z -> Prop)
      (Z::ge : Z -> Z -> Prop)
      (hd : {A} -> A -> list A -> A)
      (concatenate_rows : list (list Z) -> list Z -> list Z)
      (LargestConcatenation : list (list Z) -> list Z -> list Z -> Prop)
 */
/*@ Import Coq Require Import PVbench.Algorithms.concatenating_numbers.rocq.spec_lib */
/*@ Extern Coq
  (CNPlacedPivot : list (list Z) -> list Z -> list (list Z) -> list Z -> Z -> Z -> Z -> Prop)
  (CNArrayExcept : Z -> Z -> list Z -> Z -> Z -> Assertion)
  (IntArray::seg : Z -> Z -> Z -> list Z -> Assertion)
  (IntArray::undef_full : Z -> Z -> Assertion)
  (IntArray::undef_seg : Z -> Z -> Z -> Assertion)
  (sublist : {A} -> Z -> Z -> list A -> list A)
  (CNDigit : list (list Z) -> list Z -> Z -> Z -> Z -> Z -> Prop)
  (CNValid : list (list Z) -> list Z -> Z -> Z -> Prop)
  (CNPartition : list (list Z) -> list Z -> list (list Z) -> list Z -> Z -> Z -> Z -> Z -> Prop)
  (CNSortResult : list (list Z) -> list Z -> list (list Z) -> list Z -> Z -> Z -> Prop)
  (CNComparisonPrefix : list (list Z) -> list Z -> Z -> Z -> Z -> Z -> Prop)
  (CNComparison : list (list Z) -> list Z -> Z -> Z -> Z -> Prop)
  (CNScanSwap : list (list Z) -> list Z -> list (list Z) -> list Z -> Z -> Z -> Z -> Z -> Z -> Z -> Prop)
  (CNPivotSwap : list (list Z) -> list Z -> list (list Z) -> list Z -> Z -> Z -> Z -> Z -> Z -> Prop)
  (CNOrderedPermutation : list (list Z) -> list Z -> list (list Z) -> list Z -> Prop)
  (CNCopyPrefix : list (list Z) -> list Z -> Z -> Z -> list Z)
 */

void quicksort_numbers(int *numbers, int *lengths, int count,
                       int number_width, int low, int high)
/*@ With (r0 : list (list Z)) (l0 : list Z)
    Require
      1 <= count && count <= 20 &&
      1 <= number_width && number_width <= 10 &&
      0 <= low && low <= high && high < count &&
      CNValid(r0, l0, count, number_width) &&
      IntArray2::full(numbers, count, number_width, r0) *
      IntArray::full(lengths, count, l0)
    Ensure exists r l,
      CNValid(r, l, count, number_width) &&
      CNSortResult(r0, l0, r, l, low, high) &&
      IntArray2::full(numbers, count, number_width, r) *
      IntArray::full(lengths, count, l)
 */
{
    if (0 <= low && low < high && high < count) {
        int pivot_length = lengths[high];
        int boundary = low - 1;
        int scan;
        int pivot;
        /*@ Inv Assert
          exists r l,
          numbers == numbers@pre && lengths == lengths@pre &&
          count == count@pre && number_width == number_width@pre &&
          low == low@pre && high == high@pre &&
          1 <= count && count <= 20 && 1 <= number_width && number_width <= 10 &&
          0 <= low && low <= high && high < count &&
          CNValid(r, l, count, number_width) &&
          low <= scan && scan <= high && low - 1 <= boundary && boundary < scan &&
          pivot_length == Znth(high, l, 0) &&
          1 <= pivot_length && pivot_length <= number_width &&
          CNPartition(r0, l0, r, l, low, high, scan, boundary) &&
          IntArray2::full(numbers, count, number_width, r) *
          IntArray::full(lengths, count, l) *
          undef_data_at(&pivot, int)
         */
        for (scan = low; scan < high; ++scan) {
            int current_length = lengths[scan];
            int total_length = current_length + pivot_length;
            int comparison = 0;
            int position;
            /*@ Inv Assert
          exists r l,
          numbers == numbers@pre && lengths == lengths@pre &&
          count == count@pre && number_width == number_width@pre &&
          low == low@pre && high == high@pre &&
          1 <= count && count <= 20 && 1 <= number_width && number_width <= 10 &&
          0 <= low && low <= high && high < count &&
          CNValid(r, l, count, number_width) &&
          low <= scan && scan <= high && low - 1 <= boundary && boundary < scan &&
          pivot_length == Znth(high, l, 0) &&
          1 <= pivot_length && pivot_length <= number_width &&
          CNPartition(r0, l0, r, l, low, high, scan, boundary) &&
          current_length == Znth(scan, l, 0) &&
          1 <= current_length && current_length <= number_width &&
          total_length == current_length + pivot_length &&
          0 <= position && position <= total_length && comparison == 0 &&
          CNComparisonPrefix(r, l, scan, high, position, comparison) &&
          IntArray2::full(numbers, count, number_width, r) *
          IntArray::full(lengths, count, l) *
          undef_data_at(&pivot, int)
         */
            for (position = 0; position < total_length; ++position) {
                int left_digit;
                int right_digit;
                if (position < current_length) {
                    left_digit = numbers[scan * number_width + position];
                } else {
                    left_digit = numbers[high * number_width +
                                         (position - current_length)];
                }
            /*@ Assert
          exists r l,
          numbers == numbers@pre && lengths == lengths@pre &&
          count == count@pre && number_width == number_width@pre &&
          low == low@pre && high == high@pre &&
          1 <= count && count <= 20 && 1 <= number_width && number_width <= 10 &&
          0 <= low && low <= high && high < count &&
          CNValid(r, l, count, number_width) &&
          low <= scan && scan < high && low - 1 <= boundary && boundary < scan &&
          pivot_length == Znth(high, l, 0) &&
          1 <= pivot_length && pivot_length <= number_width &&
          CNPartition(r0, l0, r, l, low, high, scan, boundary) &&
          current_length == Znth(scan, l, 0) &&
          1 <= current_length && current_length <= number_width &&
          total_length == current_length + pivot_length &&
          0 <= position && position < total_length && comparison == 0 &&
          CNComparisonPrefix(r, l, scan, high, position, comparison) &&
          CNDigit(r, l, scan, high, position, left_digit) &&
          0 <= left_digit && left_digit <= 9 &&
          IntArray2::full(numbers, count, number_width, r) *
          IntArray::full(lengths, count, l) *
          undef_data_at(&pivot, int) *
          undef_data_at(&right_digit, int)
         */
                if (position < pivot_length) {
                    right_digit = numbers[high * number_width + position];
                } else {
                    right_digit = numbers[scan * number_width +
                                          (position - pivot_length)];
                }
            /*@ Assert
          exists r l,
          numbers == numbers@pre && lengths == lengths@pre &&
          count == count@pre && number_width == number_width@pre &&
          low == low@pre && high == high@pre &&
          1 <= count && count <= 20 && 1 <= number_width && number_width <= 10 &&
          0 <= low && low <= high && high < count &&
          CNValid(r, l, count, number_width) &&
          low <= scan && scan < high && low - 1 <= boundary && boundary < scan &&
          pivot_length == Znth(high, l, 0) &&
          1 <= pivot_length && pivot_length <= number_width &&
          CNPartition(r0, l0, r, l, low, high, scan, boundary) &&
          current_length == Znth(scan, l, 0) &&
          1 <= current_length && current_length <= number_width &&
          total_length == current_length + pivot_length &&
          0 <= position && position < total_length && comparison == 0 &&
          CNComparisonPrefix(r, l, scan, high, position, comparison) &&
          CNDigit(r, l, scan, high, position, left_digit) &&
          CNDigit(r, l, high, scan, position, right_digit) &&
          0 <= right_digit && right_digit <= 9 &&
          0 <= left_digit && left_digit <= 9 &&
          IntArray2::full(numbers, count, number_width, r) *
          IntArray::full(lengths, count, l) *
          undef_data_at(&pivot, int)
         */
                if (left_digit != right_digit) {
                    comparison = left_digit - right_digit;
                    break;
                }
            }
            /*@ Assert
          exists r l,
          numbers == numbers@pre && lengths == lengths@pre &&
          count == count@pre && number_width == number_width@pre &&
          low == low@pre && high == high@pre &&
          1 <= count && count <= 20 && 1 <= number_width && number_width <= 10 &&
          0 <= low && low <= high && high < count &&
          CNValid(r, l, count, number_width) &&
          low <= scan && scan <= high && low - 1 <= boundary && boundary < scan &&
          pivot_length == Znth(high, l, 0) &&
          1 <= pivot_length && pivot_length <= number_width &&
          CNPartition(r0, l0, r, l, low, high, scan, boundary) &&
          current_length == Znth(scan, l, 0) &&
          1 <= current_length && current_length <= number_width &&
          total_length == current_length + pivot_length &&
          CNComparison(r, l, scan, high, comparison) &&
          IntArray2::full(numbers, count, number_width, r) *
          IntArray::full(lengths, count, l) *
          undef_data_at(&pivot, int) *
          undef_data_at(&position, int)
         */
            if (comparison > 0) {
                int column;
                int temporary_length;
                ++boundary;
                /*@ Inv Assert
          exists r l,
          numbers == numbers@pre && lengths == lengths@pre &&
          count == count@pre && number_width == number_width@pre &&
          low == low@pre && high == high@pre &&
          1 <= count && count <= 20 && 1 <= number_width && number_width <= 10 &&
          0 <= low && low <= high && high < count &&
          low <= scan && scan < high && low <= boundary && boundary <= scan &&
          pivot_length == Znth(high, l, 0) &&
          1 <= pivot_length && pivot_length <= number_width &&
          0 <= column && column <= number_width &&
          CNScanSwap(r0, l0, r, l, low, high, scan, boundary, column, number_width) &&
          IntArray2::full(numbers, count, number_width, r) *
          IntArray::full(lengths, count, l) *
          undef_data_at(&pivot, int) *
          undef_data_at(&temporary_length, int) *
          undef_data_at(&position, int) *
          undef_data_at(&current_length, int) *
          undef_data_at(&total_length, int) *
          undef_data_at(&comparison, int)
         */
                for (column = 0; column < number_width; ++column) {
                /*@ Assert
          exists r l,
          numbers == numbers@pre && lengths == lengths@pre &&
          count == count@pre && number_width == number_width@pre &&
          low == low@pre && high == high@pre &&
          1 <= count && count <= 20 && 1 <= number_width && number_width <= 10 &&
          0 <= low && low <= high && high < count &&
          low <= scan && scan < high && low <= boundary && boundary <= scan &&
          pivot_length == Znth(high, l, 0) &&
          1 <= pivot_length && pivot_length <= number_width &&
          0 <= column && column < number_width &&
          CNScanSwap(r0, l0, r, l, low, high, scan, boundary, column, number_width) &&
          IntArray::full(lengths, count, l) *
          undef_data_at(&pivot, int) *
          undef_data_at(&temporary_length, int) *
          undef_data_at(&position, int) *
          undef_data_at(&current_length, int) *
          undef_data_at(&total_length, int) *
          undef_data_at(&comparison, int) *
          CNArrayExcept(numbers, count * number_width, concat(r), (boundary * number_width + column), (scan * number_width + column)) *
          ((boundary == scan && data_at(numbers + (boundary * number_width + column), int, Znth(column, Znth(boundary, r, nil), 0))) ||
           (boundary < scan && data_at(numbers + (boundary * number_width + column), int, Znth(column, Znth(boundary, r, nil), 0)) * data_at(numbers + (scan * number_width + column), int, Znth(column, Znth(scan, r, nil), 0))))
         */
                    int temporary_digit =
                        numbers[boundary * number_width + column];
                    numbers[boundary * number_width + column] =
                        numbers[scan * number_width + column];
                    numbers[scan * number_width + column] = temporary_digit;
                }
        /*@ Assert
          exists r l,
          numbers == numbers@pre && lengths == lengths@pre &&
          count == count@pre && number_width == number_width@pre &&
          low == low@pre && high == high@pre &&
          1 <= count && count <= 20 && 1 <= number_width && number_width <= 10 &&
          0 <= low && low <= high && high < count &&
          low <= scan && scan < high && low <= boundary && boundary <= scan &&
          pivot_length == Znth(high, l, 0) &&
          1 <= pivot_length && pivot_length <= number_width &&
          column == number_width &&
          CNScanSwap(r0, l0, r, l, low, high, scan, boundary, column, number_width) &&
          IntArray2::full(numbers, count, number_width, r) *
          CNArrayExcept(lengths, count, l, boundary, scan) *
          ((boundary == scan && data_at(lengths + boundary, int, Znth(boundary, l, 0))) ||
           (boundary < scan && data_at(lengths + boundary, int, Znth(boundary, l, 0)) * data_at(lengths + scan, int, Znth(scan, l, 0)))) *
          undef_data_at(&pivot, int) *
          undef_data_at(&temporary_length, int) *
          undef_data_at(&position, int) *
          undef_data_at(&current_length, int) *
          undef_data_at(&total_length, int) *
          undef_data_at(&comparison, int)
         */
                temporary_length = lengths[boundary];
                lengths[boundary] = lengths[scan];
                lengths[scan] = temporary_length;
            }
        }
        pivot = boundary + 1;
        /*@ Inv Assert
          exists r l,
          numbers == numbers@pre && lengths == lengths@pre &&
          count == count@pre && number_width == number_width@pre &&
          low == low@pre && high == high@pre &&
          1 <= count && count <= 20 && 1 <= number_width && number_width <= 10 &&
          0 <= low && low <= high && high < count &&
          low <= pivot && pivot <= high && boundary == pivot - 1 && scan == high &&
          pivot_length == Znth(high, l, 0) &&
          1 <= pivot_length && pivot_length <= number_width &&
          0 <= column && column <= number_width &&
          CNPivotSwap(r0, l0, r, l, low, high, pivot, column, number_width) &&
          IntArray2::full(numbers, count, number_width, r) *
          IntArray::full(lengths, count, l)
         */
        for (int column = 0; column < number_width; ++column) {
                /*@ Assert
          exists r l,
          numbers == numbers@pre && lengths == lengths@pre &&
          count == count@pre && number_width == number_width@pre &&
          low == low@pre && high == high@pre &&
          1 <= count && count <= 20 && 1 <= number_width && number_width <= 10 &&
          0 <= low && low <= high && high < count &&
          low <= pivot && pivot <= high && boundary == pivot - 1 && scan == high &&
          pivot_length == Znth(high, l, 0) &&
          1 <= pivot_length && pivot_length <= number_width &&
          0 <= column && column < number_width &&
          CNPivotSwap(r0, l0, r, l, low, high, pivot, column, number_width) &&
          IntArray::full(lengths, count, l) *
          CNArrayExcept(numbers, count * number_width, concat(r), (pivot * number_width + column), (high * number_width + column)) *
          ((pivot == high && data_at(numbers + (pivot * number_width + column), int, Znth(column, Znth(pivot, r, nil), 0))) ||
           (pivot < high && data_at(numbers + (pivot * number_width + column), int, Znth(column, Znth(pivot, r, nil), 0)) * data_at(numbers + (high * number_width + column), int, Znth(column, Znth(high, r, nil), 0))))
         */
            int temporary_digit =
                numbers[pivot * number_width + column];
            numbers[pivot * number_width + column] =
                numbers[high * number_width + column];
            numbers[high * number_width + column] = temporary_digit;
        }
        /*@ Assert
          exists r l,
          numbers == numbers@pre && lengths == lengths@pre &&
          count == count@pre && number_width == number_width@pre &&
          low == low@pre && high == high@pre &&
          1 <= count && count <= 20 && 1 <= number_width && number_width <= 10 &&
          0 <= low && low <= high && high < count &&
          low <= pivot && pivot <= high && boundary == pivot - 1 && scan == high &&
          pivot_length == Znth(high, l, 0) &&
          1 <= pivot_length && pivot_length <= number_width &&
                    CNPivotSwap(r0, l0, r, l, low, high, pivot, number_width, number_width) &&
          IntArray2::full(numbers, count, number_width, r) *
          CNArrayExcept(lengths, count, l, pivot, high) *
          ((pivot == high && data_at(lengths + pivot, int, Znth(pivot, l, 0))) ||
           (pivot < high && data_at(lengths + pivot, int, Znth(pivot, l, 0)) * data_at(lengths + high, int, Znth(high, l, 0))))
         */
        lengths[high] = lengths[pivot];
        lengths[pivot] = pivot_length;
        /*@ Assert exists r l,
          numbers == numbers@pre && lengths == lengths@pre &&
          count == count@pre && number_width == number_width@pre &&
          low == low@pre && high == high@pre &&
          1 <= count && count <= 20 && 1 <= number_width && number_width <= 10 &&
          0 <= low && low <= pivot && pivot <= high && high < count &&
          CNValid(r, l, count, number_width) &&
          CNPlacedPivot(r0, l0, r, l, low, high, pivot) &&
          IntArray2::full(numbers, count, number_width, r) *
          IntArray::full(lengths, count, l) *
          undef_data_at(&scan, int) * undef_data_at(&boundary, int) *
          undef_data_at(&pivot_length, int)
         */
        if (pivot > low) {
            quicksort_numbers(numbers, lengths, count, number_width,
                              low, pivot - 1)                                                                      ;
            if (pivot < high) {
                quicksort_numbers(numbers, lengths, count, number_width,
                                  pivot + 1, high)                                                      ;
            }
        } else if (pivot < high) {
            quicksort_numbers(numbers, lengths, count, number_width,
                              pivot + 1, high)                                                      ;
        }
    }
}
int* concatenating_numbers(int *numbers, int count, int number_width,
                          int *lengths, int *result)
/*@ With (rows : list (list Z)) (lens : list Z) (flat : list Z)
    Require
      1 <= count && count <= 20 &&
      1 <= number_width && number_width <= 10 &&
      1 <= sum(lens) && sum(lens) <= 200 &&
      Zlength(rows) == count &&
      Zlength(lens) == count &&
      Forall(eq(number_width), map(Zlength, rows)) &&
      Forall(Z::le(1), lens) &&
      Forall(Z::ge(number_width), lens) &&
      Forall(Z::le(1), map(hd(0), rows)) &&
      Forall(Z::ge(9), map(hd(0), rows)) &&
      Forall(Z::le(0), concatenate_rows(rows, lens)) &&
      Forall(Z::ge(9), concatenate_rows(rows, lens)) &&
      flat == concat(rows) &&
      Forall(Z::ge(1000000000), DecimalRowValues(rows, lens)) &&
      IntArray2::full(numbers, count, number_width, rows) *
      IntArray::full(lengths, count, lens) *
      IntArray::undef_full(result, sum(lens))
    Ensure
      exists lens1 rows1 output,
        __return == result &&
        LargestConcatenation(rows, lens, output) &&
        IntArray2::full(numbers, count, number_width, rows1) *
        IntArray::full(lengths, count, lens1) *
        IntArray::full(result, sum(lens), output)
 */
{
    int result_length = 0;
    int i;
    if (count > 1) {
        quicksort_numbers(numbers, lengths, count, number_width,
                          0, count - 1)                                                   ;
    }
    /*@ Inv Assert
          exists r l output,
          numbers == numbers@pre && lengths == lengths@pre && result == result@pre &&
          count == count@pre && number_width == number_width@pre &&
          1 <= count && count <= 20 && 1 <= number_width && number_width <= 10 &&
          1 <= sum(lens) && sum(lens) <= 200 &&
          CNValid(r, l, count, number_width) &&
          CNOrderedPermutation(rows, lens, r, l) &&
          0 <= i && i <= count &&
          result_length == sum(sublist(0, i, l)) &&
          0 <= result_length && result_length <= sum(lens) &&
          output == concatenate_rows(sublist(0, i, r), sublist(0, i, l)) &&
          IntArray2::full(numbers, count, number_width, r) *
          IntArray::full(lengths, count, l) *
          IntArray::seg(result, 0, result_length, output) *
          IntArray::undef_seg(result, result_length, sum(lens))
         */
    for (i = 0; i < count; ++i) {
        int j;
        /*@ Inv Assert
          exists r l output,
          numbers == numbers@pre && lengths == lengths@pre && result == result@pre &&
          count == count@pre && number_width == number_width@pre &&
          1 <= count && count <= 20 && 1 <= number_width && number_width <= 10 &&
          1 <= sum(lens) && sum(lens) <= 200 &&
          CNValid(r, l, count, number_width) &&
          CNOrderedPermutation(rows, lens, r, l) &&
          0 <= i && i < count &&
          1 <= Znth(i, l, 0) && Znth(i, l, 0) <= number_width &&
          0 <= j && j <= Znth(i, l, 0) &&
          result_length == sum(sublist(0, i, l)) + j &&
          0 <= result_length && result_length <= sum(lens) &&
          result_length + Znth(i, l, 0) - j <= sum(lens) &&
          output == CNCopyPrefix(r, l, i, j) &&
          IntArray2::full(numbers, count, number_width, r) *
          IntArray::full(lengths, count, l) *
          IntArray::seg(result, 0, result_length, output) *
          IntArray::undef_seg(result, result_length, sum(lens))
         */
        for (j = 0; j < lengths[i]; ++j) {
            result[result_length] = numbers[i * number_width + j];
            ++result_length;
        }
    }
    return result;
}
