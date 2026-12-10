module

public import SpectralRegularisation

@[expose] public section

/-! Input Nat0=k,15=source,17=arena. The source matrix is copied before mutation. All
complex zero tests are actual real branchEQ tests on both stored words. No determinant,
pivot, inverse, trace or nonzero witness is a runtime input. -/
noncomputable section
set_option autoImplicit false
namespace NLAExactPivotDeterminantDraft
open DeterministicSpectralRegularisation

def determinantProgram : Program := [
  -- start
  .indexLiteral 42600 0 1,
  .indexLiteral 42601 1 2,
  .indexLiteral 42602 2 3,
  .indexAdd 42603 0 42600 4,
  .indexAdd 42604 15 42600 5,
  .indexAdd 42605 17 42600 6,
  .indexMul 42606 42603 42603 7,
  .indexMul 42607 42606 42602 8,
  .indexAdd 42610 42600 42600 9,
  .indexAdd 42611 42604 42600 10,
  .indexAdd 42612 42605 42600 11,
  .literal 0 0 12,
  .literal 1 1 13,
  .literal 2 1 14,
  .literal 3 0 15,
  -- copy_guard
  .indexBranchLT 42610 42607 16 22,
  -- copy_body
  .read 4 42611 17,
  .write 42612 4 18,
  .indexAdd 42611 42611 42601 19,
  .indexAdd 42612 42612 42601 20,
  .indexAdd 42610 42610 42601 21,
  .copy 0 0 15,
  -- pivot_init
  .indexAdd 42620 42600 42600 23,
  -- pivot_guard
  .indexBranchLT 42620 42603 24 131,
  -- search_init
  .indexAdd 42621 42620 42600 25,
  -- search_guard
  .indexBranchLT 42621 42603 26 129,
  -- search_load
  .indexMul 42630 42621 42603 27,
  .indexAdd 42630 42630 42620 28,
  .indexMul 42630 42630 42602 29,
  .indexAdd 42630 42630 42605 30,
  .indexAdd 42631 42630 42601 31,
  .read 4 42630 32,
  .read 5 42631 33,
  .branchEQ 4 0 34 37,
  -- search_imag
  .branchEQ 5 0 35 37,
  -- search_advance
  .indexAdd 42621 42621 42601 36,
  .copy 0 0 25,
  -- found
  .indexBranchLT 42620 42621 38 62,
  -- swap_init
  .indexAdd 42624 42600 42600 39,
  -- swap_guard
  .indexBranchLT 42624 42603 40 60,
  -- swap_body
  .indexMul 42630 42620 42603 41,
  .indexAdd 42630 42630 42624 42,
  .indexMul 42630 42630 42602 43,
  .indexAdd 42630 42630 42605 44,
  .indexAdd 42631 42630 42601 45,
  .indexMul 42632 42621 42603 46,
  .indexAdd 42632 42632 42624 47,
  .indexMul 42632 42632 42602 48,
  .indexAdd 42632 42632 42605 49,
  .indexAdd 42633 42632 42601 50,
  .read 4 42630 51,
  .read 5 42631 52,
  .read 6 42632 53,
  .read 7 42633 54,
  .write 42630 6 55,
  .write 42631 7 56,
  .write 42632 4 57,
  .write 42633 5 58,
  .indexAdd 42624 42624 42601 59,
  .copy 0 0 39,
  -- swap_sign
  .sub 2 0 2 61,
  .sub 3 0 3 62,
  -- pivot_load
  .indexMul 42630 42620 42603 63,
  .indexAdd 42630 42630 42620 64,
  .indexMul 42630 42630 42602 65,
  .indexAdd 42630 42630 42605 66,
  .indexAdd 42631 42630 42601 67,
  .read 4 42630 68,
  .read 5 42631 69,
  .mul 10 4 4 70,
  .mul 11 5 5 71,
  .add 10 10 11 72,
  .mul 6 2 4 73,
  .mul 7 3 5 74,
  .sub 6 6 7 75,
  .mul 7 2 5 76,
  .mul 11 3 4 77,
  .add 7 7 11 78,
  .copy 2 6 79,
  .copy 3 7 80,
  .indexAdd 42622 42620 42601 81,
  -- row_guard
  .indexBranchLT 42622 42603 82 127,
  -- factor_load
  .indexMul 42630 42622 42603 83,
  .indexAdd 42630 42630 42620 84,
  .indexMul 42630 42630 42602 85,
  .indexAdd 42630 42630 42605 86,
  .indexAdd 42631 42630 42601 87,
  .read 6 42630 88,
  .read 7 42631 89,
  .mul 12 6 4 90,
  .mul 11 7 5 91,
  .add 12 12 11 92,
  .mul 13 7 4 93,
  .mul 11 6 5 94,
  .sub 13 13 11 95,
  .div 12 12 10 96,
  .div 13 13 10 97,
  .indexAdd 42623 42620 42600 98,
  -- col_guard
  .indexBranchLT 42623 42603 99 125,
  -- eliminate
  .indexMul 42630 42622 42603 100,
  .indexAdd 42630 42630 42623 101,
  .indexMul 42630 42630 42602 102,
  .indexAdd 42630 42630 42605 103,
  .indexAdd 42631 42630 42601 104,
  .indexMul 42632 42620 42603 105,
  .indexAdd 42632 42632 42623 106,
  .indexMul 42632 42632 42602 107,
  .indexAdd 42632 42632 42605 108,
  .indexAdd 42633 42632 42601 109,
  .read 14 42630 110,
  .read 15 42631 111,
  .read 16 42632 112,
  .read 17 42633 113,
  .mul 18 12 16 114,
  .mul 20 13 17 115,
  .sub 18 18 20 116,
  .mul 19 12 17 117,
  .mul 20 13 16 118,
  .add 19 19 20 119,
  .sub 14 14 18 120,
  .sub 15 15 19 121,
  .write 42630 14 122,
  .write 42631 15 123,
  .indexAdd 42623 42623 42601 124,
  .copy 0 0 98,
  -- row_advance
  .indexAdd 42622 42622 42601 126,
  .copy 0 0 81,
  -- pivot_advance
  .indexAdd 42620 42620 42601 128,
  .copy 0 0 23,
  -- singular
  .literal 2 0 130,
  .literal 3 0 131,
  -- return
  .copy 8 2 132,
  .copy 9 3 133,
  .indexAdd 0 42603 42600 134,
  .indexAdd 16 42605 42600 135,
  .indexAdd 17 42605 42607 136,
  -- halt
  .halt
]

end NLAExactPivotDeterminantDraft
