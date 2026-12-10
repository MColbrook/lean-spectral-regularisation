module

/- Attributed higher-client port of ReferenceCauchyPencilTableControlWork; original guarded
source SHA256 a4d03009e4ae577c0204c9c51fd281ceb4b62e09829d3480f832f2174675e9eb. Actual
polynomial execution is retargeted to the proved quotient-FFT backend and fixed radix32
layout; all runtime dimensions, input norms, source bounds and output/frame meanings are
preserved. -/
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyPencilTablePrefixWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientReferenceCauchyPencilTableControl
open DeterministicSpectralRegularisation NLAFFTClientReferenceCauchyPencilTableProgram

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

end NLAFFTClientReferenceCauchyPencilTableControl
