module

/- Attributed actual arbitrary-query cofactor consumer port of
ReferenceCauchyQueryTableControlWork; original source SHA256
686c8a67ac9d4d375efb325625e39472b7973d995918bb76018f41b70fa3f0cc. Actual polynomial calls
use the verified fixed32 FFT backend. The internal compile-time radix threshold is 32; every
runtime dimension, independent rank, zero dimension, repeated query, source span, Away
premise, physical value and original frame is retained. -/
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyQueryTablePrefixWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientReferenceCauchyQueryTableControl
open DeterministicSpectralRegularisation NLAFFTClientReferenceCauchyQueryTableProgram

theorem row_instruction (radix : ℕ) : (tableProgram radix)[address radix 5]?=
    some (.indexBranchLT 43602 43601 (address radix 6) (address radix 10)) := by
  rw [program_split radix 5 (by decide),←beforeBlocks_length radix 5 (by decide)]
  simpa only [block,List.append_assoc,List.singleton_append] using
    instruction_at_prefix (beforeBlocks radix 5) (afterBlocks radix 5)
      (.indexBranchLT 43602 43601 (address radix 6) (address radix 10))

theorem column_instruction (radix : ℕ) : (tableProgram radix)[address radix 6]?=
    some (.indexBranchLT 43603 43601 (address radix 7) (address radix 9)) := by
  rw [program_split radix 6 (by decide),←beforeBlocks_length radix 6 (by decide)]
  simpa only [block,List.append_assoc,List.singleton_append] using
    instruction_at_prefix (beforeBlocks radix 6) (afterBlocks radix 6)
      (.indexBranchLT 43603 43601 (address radix 7) (address radix 9))

theorem bump_instruction (radix : ℕ) : (tableProgram radix)[address radix 8]?=
    some (.indexAdd 43603 43603 43800 (address radix 6)) := by
  rw [program_split radix 8 (by decide),←beforeBlocks_length radix 8 (by decide)]
  simpa only [block,List.append_assoc,List.singleton_append] using
    instruction_at_prefix (beforeBlocks radix 8) (afterBlocks radix 8)
      (.indexAdd 43603 43603 43800 (address radix 6))

end NLAFFTClientReferenceCauchyQueryTableControl
