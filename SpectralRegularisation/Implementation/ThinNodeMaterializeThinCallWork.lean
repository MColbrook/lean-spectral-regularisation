module

public import SpectralRegularisation.Implementation.ThinNodeMaterializeSetupWork

@[expose] public section

noncomputable section
namespace NLAThinNodeMaterializeThinCall
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLARectangularCropRoot NLAThinNodeMaterializeProgram NLAThinNodeMaterializeSetup

def workspaceEnd (q R : ℕ) (d : Data) : ℕ :=
  max (freshBase d+2*d.n*d.n)
    (NLAUniformThinProductGridInvariant.workspaceEnd q R d.n d.w d.u d.v (freshBase d))

theorem readMatrix_eq_readRect (memory : ℕ → ℝ) (base n : ℕ) :
    NLAMatrixMemoryRefinement.readMatrix memory base n = readRect memory base n n := rfl

theorem readLeft_eq_readRect (memory : ℕ → ℝ) (base n w : ℕ) :
    NLAThinTileInputs.readLeft memory base n w = readRect memory base n w := by
  funext i j
  simp [NLAThinTileInputs.readLeft,NLARectangularTileGeometry.readCell,
    NLARectangularTileGeometry.address,readRect,Nat.mul_comm]

theorem readRight_eq_readRect (memory : ℕ → ℝ) (base n w : ℕ) :
    NLAThinTileInputs.readRight memory base n w = readRect memory base w n := by
  funext i j
  simp [NLAThinTileInputs.readRight,NLARectangularTileGeometry.readCell,
    NLARectangularTileGeometry.address,readRect,Nat.mul_comm]

/-- Actual charged argument writes and the complete thin product. Its result
is an ordinary numerator matrix in the computed temporary array. -/
theorem thin_call {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (d : Data) (s : MachineState) (h : Caches d s) :
    ∃ ticks final, ChainExecution [program thinArguments,NLAUniformThinProductProgram.thinProductProgram scheme]
      s ticks final ∧ ticks ≤ NLAUniformThinProductRoot.rootClock q R d.n d.w+7 ∧
      readRect final.memory (freshBase d) d.n d.n =
        readRect s.memory d.u d.n d.w*readRect s.memory d.v d.w d.n ∧ Caches d final ∧
      (∀ x, x < freshBase d ∨ workspaceEnd q R d ≤ x → final.memory x = s.memory x) ∧
      (∀ i, 2100 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i = s.registers i) := by
  let ready := run thinArguments {s with pc := 0}
  obtain ⟨heArgs,hhArgs,hpArgs⟩ := program_correct thinArguments {s with pc := 0} rfl
  have hArgsFrame (i : ℕ) (hi : 2100 ≤ i) : ready.indices i = s.indices i := by
    apply run_index_outside
    simp [thinArguments,destination]
    omega
  have hRaw : NLAUniformThinProductSetup.RawInputs d.n d.w d.u d.v (freshBase d)
      {ready with pc := 0} := by
    constructor <;> simp [ready,thinArguments,run,applyAssignment,value,destination,
      h.n_eq,h.w_eq,h.u_eq,h.v_eq,h.fresh_eq,h.zero]
  obtain ⟨t,final,he,hh,hp,ht,hValue,hRawFinal,hm,hi,hr⟩ :=
    NLAUniformThinProductRoot.thinProductProgram_correct scheme hq d.n d.w d.u d.v
      (freshBase d) {ready with pc := 0} rfl hRaw
  have hmArgs : ready.memory = s.memory := run_memory _ _
  have hrArgs : ready.registers = s.registers := run_reals _ _
  rw [hmArgs,readMatrix_eq_readRect,readLeft_eq_readRect,readRight_eq_readRect] at hValue
  have tailTrace := ChainExecution.cons (NLAUniformThinProductProgram.thinProductProgram scheme)
    [] ready final final t 0 he hh (ChainExecution.nil final)
  refine ⟨5+1+(t+1+0),final,ChainExecution.cons (program thinArguments) _ s ready final 5 _
    heArgs hhArgs tailTrace,by omega,hValue,?_,?_,?_,?_⟩
  · apply Caches.transfer d h
    intro i hlo hhi
    exact (hi i (by omega)).trans (hArgsFrame i hlo)
  · intro x hx
    have hFresh := (NLAUniformThinProductGeometry.fresh_covers d.n d.w d.u d.v (freshBase d)).2.2
    have hEnd1 := le_max_left (freshBase d+2*d.n*d.n)
      (NLAUniformThinProductGridInvariant.workspaceEnd q R d.n d.w d.u d.v (freshBase d))
    have hEnd2 := le_max_right (freshBase d+2*d.n*d.n)
      (NLAUniformThinProductGridInvariant.workspaceEnd q R d.n d.w d.u d.v (freshBase d))
    change x < freshBase d ∨ max _ _ ≤ x at hx
    exact (hm x (by omega) (by omega)).trans (congrFun hmArgs x)
  · intro i hi'
    exact (hi i (by omega)).trans (hArgsFrame i hi')
  · intro i hi'
    exact (hr i hi').trans (congrFun hrArgs i)

end NLAThinNodeMaterializeThinCall
