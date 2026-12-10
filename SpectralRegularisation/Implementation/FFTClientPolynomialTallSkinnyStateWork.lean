module

/- Attributed source port of PolynomialTallSkinnyStateWork; original pinned source SHA256 e07eddf95f1241784b3176b6be8215182dd40b1cb0439a02c622f5a04a285edc. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialTallSkinnyDataWork

@[expose] public section

noncomputable section
namespace NLAFFTClientPolynomialTallSkinnyState
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAFFTClientPolynomialTallSkinnyProgram NLAFFTClientPolynomialTallSkinnyData
variable {q R : ℕ}

theorem counted_transfer_low (L : Layout) (s t : MachineState) (hc : Counted L s)
    (hi : ∀ i, 15000 ≤ i → i ≤ 15028 → t.indices i=s.indices i) : Counted L t := by
  refine ⟨params_transfer L s t hc.params ?_,(hi 15026 (by omega) (by omega)).trans hc.rows,
    (hi 15027 (by omega) (by omega)).trans hc.inner⟩
  intro i hslot
  exact hi i (by dsimp only [paramSlot] at hslot;omega) (by dsimp only [paramSlot] at hslot;omega)

theorem counted_run_high (L : Layout) (args : List Assignment) (s : MachineState) (hc : Counted L s)
    (hWrites : ∀ a∈args, 15100 ≤ destination a) : Counted L (run args s) := by
  apply counted_transfer_low L s _ hc
  intro i hil hiu
  apply run_index_outside
  intro a ha
  have h:=hWrites a ha
  omega

theorem counted_bump (L : Layout) (s : MachineState) (hc : Counted L s)
    (counter one pc : ℕ) (hCounter : 15100 ≤ counter) :
    Counted L (countedLoopBump s counter one pc) := by
  apply counted_transfer_low L s _ hc
  intro i hil hiu
  simp [countedLoopBump,show i ≠ counter by omega]

theorem inner_initial_pointers (L : Layout) (outer : ℕ) (s : MachineState)
    (hOuter : s.indices 15100=outer) (hStart : s.indices 15101=outer*L.order) :
    Pointers L outer 0 (run innerInitialAssignments s) := by
  constructor <;> simp [innerInitialAssignments,run,applyAssignment,destination,value,hOuter,hStart]

theorem inner_advanced_pointers (L : Layout) (outer inner : ℕ) (s : MachineState)
    (hc : Params L s) (hp : Pointers L outer inner s) (pc : ℕ) :
    Pointers L outer (inner+1)
      (countedLoopBump (run innerAdvanceAssignments s) 15102 15011 pc) := by
  constructor <;> simp [countedLoopBump,innerAdvanceAssignments,run,applyAssignment,destination,value,
    hp.outer_eq,hp.rowStart_eq,hp.inner_eq,hp.innerStart_eq,hc.order_eq,hc.one_eq,Nat.add_mul]

theorem outer_advanced_pointers (L : Layout) (outer inner : ℕ) (s : MachineState)
    (hc : Params L s) (hp : Pointers L outer inner s) (pc : ℕ) :
    Pointers L (outer+1) inner
      (countedLoopBump (run outerAdvanceAssignments s) 15100 15011 pc) := by
  constructor <;> simp [countedLoopBump,outerAdvanceAssignments,run,applyAssignment,destination,value,
    hp.outer_eq,hp.rowStart_eq,hp.inner_eq,hp.innerStart_eq,hc.order_eq,hc.one_eq,Nat.add_mul]

theorem outer_guard_instruction (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) :
    (tallSkinnyProgram K scheme)[address K scheme 9]?=
      some (.indexBranchLT 15100 15026 (address K scheme 10) (address K scheme 22)) := by
  rw [program_split K scheme 9 (by decide),←beforeBlocks_length K scheme 9 (by decide)]
  simp [block]

theorem inner_guard_instruction (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) :
    (tallSkinnyProgram K scheme)[address K scheme 11]?=
      some (.indexBranchLT 15102 15027 (address K scheme 12) (address K scheme 20)) := by
  rw [program_split K scheme 11 (by decide),←beforeBlocks_length K scheme 11 (by decide)]
  simp [block]

theorem inner_bump_instruction (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) :
    (tallSkinnyProgram K scheme)[address K scheme 19]?=
      some (.indexAdd 15102 15102 15011 (address K scheme 11)) := by
  rw [program_split K scheme 19 (by decide),←beforeBlocks_length K scheme 19 (by decide)]
  simp [block]

theorem outer_bump_instruction (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) :
    (tallSkinnyProgram K scheme)[address K scheme 21]?=
      some (.indexAdd 15100 15100 15011 (address K scheme 9)) := by
  rw [program_split K scheme 21 (by decide),←beforeBlocks_length K scheme 21 (by decide)]
  simp [block]

end NLAFFTClientPolynomialTallSkinnyState
