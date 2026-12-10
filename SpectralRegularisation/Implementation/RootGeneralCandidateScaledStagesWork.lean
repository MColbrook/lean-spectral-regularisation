module

public import SpectralRegularisation.Implementation.RootGeneralCandidateProgramWork
public import SpectralRegularisation.Implementation.RootGeneralCandidateCoefficientsWork

@[expose] public section

/-! The last two stages divide the computed right cofactor columns by their
own positive estimates. The basis and the estimates remain live in memory. -/
noncomputable section
set_option autoImplicit false
namespace NLARootGeneralCandidate
open DeterministicSpectralRegularisation Matrix NLANaturalIndexCode
  NLASourceDiagonalisationAccuracy NLAResolventTrueVectors NLAResolventVectorAlgebra
  NLAFFTClientCauchyDenseCanonicalData NLAFFTClientStoredCandidateMatrixPrefix

structure ScaledState {n r s : ℕ} {D : SourceData n r s} {z : Fin n → ℂ}
    (C : Choices D z) (a : MachineState) : Prop where
  dimension : a.indices 0=n
  right_rank : a.indices 1=r
  left_rank : a.indices 2=s
  scaled : ∀ k j,rawMatrix a.memory (a.indices 125022) r n k j=
    (rightSmall D.eigenvals (z j) D.Q D.F D.S).adjugate k (C.rightCol j)/(C.estimate j : ℂ)
  scaled_live : a.indices 125022+2*(r*n) ≤ a.indices 31
  basis : NLAMatrixMemoryRefinement.readMatrix a.memory (a.indices 91088) n=candidateBasis C
  basis_live : a.indices 91088+2*(n*n) ≤ a.indices 31
  estimates : ∀ j : Fin n,a.memory (a.indices 91090+2*j.val)=C.estimate j

theorem scaled_stages {n r s : ℕ} {D : SourceData n r s} {z : Fin n → ℂ}
    {raw a : MachineState} {C : Choices D z} (r0 : raw.indices 1=r) (s0 : raw.indices 2=s)
    (h : NormalizedResult n r s raw a D z C) (c : Coefficients C a) :
    ∃ (v : ℕ) (b f : MachineState),
      execute (NLANaturalIndexCode.program scaleAssignments) 5 {a with pc:=0}=some b ∧
      Halted (NLANaturalIndexCode.program scaleAssignments) b ∧
      execute NLARootStoredColumnDivision.program v {b with pc:=0}=some f ∧
      Halted NLARootStoredColumnDivision.program f ∧ v ≤ NLARootStoredColumnDivision.clock r n ∧
      ScaledState C f ∧ (∀ x,x<a.indices 31 → f.memory x=a.memory x) := by
  let b:=run scaleAssignments {a with pc:=0}
  obtain ⟨eb,hb,_⟩:=NLANaturalIndexCode.program_correct scaleAssignments {a with pc:=0} rfl
  have bm : b.memory=a.memory := run_memory _ _
  have same (i : ℕ) (hi : i<125000) : b.indices i=a.indices i := scale_index _ i (Or.inl hi)
  have b31:=same 31 (by decide)
  have h1:=h.right_rank.trans r0
  have h2:=h.left_rank.trans s0
  have inp : NLARootStoredColumnDivision.Inputs r n (a.indices 113711) (a.indices 91090) {b with pc:=0} := by
    have hi:=scale_inputs {a with pc:=0}
    change NLARootStoredColumnDivision.Inputs (a.indices 1) (a.indices 0) _ _ b at hi
    rw [h1,h.dimension] at hi
    exact ⟨hi.rows_eq,hi.cols_eq,hi.source_eq,hi.factors_eq⟩
  have hs : a.indices 113711+2*(r*n) ≤ b.indices 31 := by
    rw [b31]
    simpa only [Nat.mul_assoc] using c.right_live
  have hf : a.indices 91090+2*n ≤ b.indices 31 := by rw [b31]; exact c.factors_live
  have pos : ∀j : Fin n,0<b.memory (a.indices 91090+2*j.val) := by rw [bm]; exact h.factor_positive
  obtain ⟨v,f,ef,hh,hv,_,out⟩:=NLARootStoredColumnDivision.program_correct r n
    (a.indices 113711) (a.indices 91090) {b with pc:=0} rfl inp hs hf pos
  have mem : ∀ x,x<a.indices 31 → f.memory x=a.memory x := by
    intro x hx
    have hbnd : x<b.indices 31 := b31.symm ▸ hx
    exact (out.memory x (Or.inl hbnd)).trans (congrFun bm x)
  have idx (i : ℕ) (hi : 90000 ≤ i) (hj : i<123000) : f.indices i=a.indices i :=
    (out.indices i hi (Or.inl hj) (Or.inl (by omega))).trans (same i (by omega))
  have grow : a.indices 31 ≤ f.indices 31 := by
    rw [out.frontier]
    change _ ≤ NLARootStoredColumnDivision.endBase r n (b.indices 31)
    rw [b31]
    unfold NLARootStoredColumnDivision.endBase NLARootStoredColumnDivision.outputBase
    omega
  have basisLive : a.indices 91088+2*(n*n) ≤ a.indices 31 := by
    rw [h.right_pointer,h.frontier,h.end_pointer]
    omega
  refine ⟨v,b,f,eb,hb,ef,hh,hv,?_,mem⟩
  refine ⟨out.dimension.trans ((same 0 (by decide)).trans h.dimension),
    out.right_rank.trans ((same 1 (by decide)).trans h1),
    out.left_rank.trans ((same 2 (by decide)).trans h2),?_,?_,?_,?_,?_⟩
  · intro k j
    have w:=out.words k j
    change rawMatrix f.memory (f.indices 125022) r n k j=
      rawMatrix b.memory (a.indices 113711) r n k j/(b.memory (a.indices 91090+2*j.val) : ℂ) at w
    rw [bm,c.right] at w
    rw [h.estimate]
    exact w
  · rw [out.output_pointer,out.frontier]
    exact le_rfl
  · rw [idx 91088 (by decide) (by decide),←h.basis]
    apply Matrix.ext
    intro i j
    rw [NLARootSeedDualRowsMeaning.readMatrix_entry,NLARootSeedDualRowsMeaning.readMatrix_entry]
    exact NLAFFTClientStoredCandidatePrefix.complex_prefix (a.indices 31) (a.indices 91088)
      (n*n) a f mem basisLive (i.val*n+j.val) (NLAFFTClientStoredCandidatePrefix.row_index_lt n n i.val j.val i.isLt j.isLt)
  · rw [idx 91088 (by decide) (by decide)]
    exact basisLive.trans grow
  · intro j
    rw [idx 91090 (by decide) (by decide),h.estimate]
    apply mem
    have := c.factors_live
    have := j.isLt
    omega

end NLARootGeneralCandidate
end
