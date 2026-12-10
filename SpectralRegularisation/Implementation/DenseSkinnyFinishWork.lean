module

public import SpectralRegularisation.Implementation.DenseSkinnyCompletionWork
public import SpectralRegularisation.Implementation.CoherentRealRegisterFrames1490Dependency

@[expose] public section

noncomputable section
namespace NLADenseSkinnyFinish
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
open NLADenseSkinnyProgram NLADenseSkinnySetup NLADenseSkinnyInitialization NLADenseSkinnyGeometry
open NLADenseSkinnyControl NLADenseSkinnyGridInvariant NLADenseSkinnyCompletion

theorem zero_trace {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R)
    (n w a b out : ℕ) (s : MachineState) (h : RawInputs n w a b out s) (hz : s.indices 1617 = 0) :
    ∃ ticks final, ChainExecution (sources scheme 1) s ticks final ∧ ticks ≤ 8*n*w+11 ∧
      NLADenseSkinnyTileInputs.readSkinny final.memory out n w = 0 ∧
      RawInputs n w a b out final ∧
      (∀ x, x < out ∨ out+2*n*w ≤ x → final.memory x = s.memory x) ∧
      (∀ i, 1630 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i = s.registers i) := by
  let args := run zeroArguments {s with pc := 0}
  obtain ⟨heArgs,hhArgs,hpArgs⟩ := program_correct zeroArguments {s with pc := 0} rfl
  have hArgs : args.indices 0 = 2*n*w ∧ args.indices 16 = out := by
    simp [args,zeroArguments,run,applyAssignment,value,destination,h.n_eq,h.w_eq,h.output_eq,hz,
      Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]
  have hmArgs : args.memory = s.memory := run_memory _ _
  have hrArgs : args.registers = s.registers := run_reals _ _
  have hiArgs (i : ℕ) (hi : 1630 ≤ i) : args.indices i = s.indices i := by
    apply run_index_outside
    simp [zeroArguments,destination]
    omega
  have hRawArgs : RawInputs n w a b out args := h.transfer (by
    intro i hlo hhi
    apply run_index_outside
    simp [zeroArguments,destination]
    omega)
  obtain ⟨t,final,he,hh,hp,ht,hWords,hm,hCount,hPtr,hi,hr⟩ :=
    NLAMemoryZero.zeroProgram_correct (2*n*w) out {args with pc := 0} rfl hArgs.1 hArgs.2
  have hTail := ChainExecution.cons NLAMemoryZero.zeroProgram [] args final final t 0 he hh (ChainExecution.nil final)
  have hAll := ChainExecution.cons (program zeroArguments) _ s args final 4 _ heArgs hhArgs hTail
  have hRawFinal := hRawArgs.transfer (by intro i hlo hhi;exact hi i (by omega))
  refine ⟨4+1+(t+1+0),final,hAll,by nlinarith only [ht],readSkinny_zero final.memory out n w hWords,
    hRawFinal,?_,?_,?_⟩
  · intro x hx;exact (hm x hx).trans (congrFun hmArgs x)
  · intro i hi';exact (hi i (by omega)).trans (hiArgs i hi')
  · intro i hi';exact (hr i (by omega)).trans (congrFun hrArgs i)

/-- The n by w output is the contiguous prefix of the padded N by w output.
Every ordinary real word is copied; this uses no rectangular-array oracle. -/
theorem crop_trace {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R)
    (n w a b out : ℕ) (s : MachineState) (h : Caches n w a b out s) :
    ∃ ticks final, ChainExecution (sources scheme 10) s ticks final ∧ ticks ≤ 12*n*w+13 ∧
      NLADenseSkinnyTileInputs.readSkinny final.memory out n w =
        NLADenseSkinnyTileInputs.readSkinny s.memory (freshBase n w a b out) n w ∧
      (∀ x, x < out ∨ out+2*n*w ≤ x → final.memory x = s.memory x) ∧
      (∀ i, 1600 ≤ i → i ≠ 1620 → final.indices i = s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i = s.registers i) := by
  let args := run cropArguments {s with pc := 0}
  obtain ⟨heArgs,hhArgs,hpArgs⟩ := program_correct cropArguments {s with pc := 0} rfl
  have hArgs : args.indices 0 = 2*n*w ∧ args.indices 15 = freshBase n w a b out ∧ args.indices 16 = out := by
    simp [args,cropArguments,run,applyAssignment,value,destination,h.n_eq,h.w_eq,h.fresh,h.output_eq,h.zero,
      Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]
  have hmArgs : args.memory = s.memory := run_memory _ _
  have hrArgs : args.registers = s.registers := run_reals _ _
  have hiArgs (i : ℕ) (hi : 1600 ≤ i) (hScratch : i ≠ 1620) : args.indices i = s.indices i := by
    apply run_index_outside
    simp [cropArguments,destination]
    omega
  have hOutEnd := (fresh_covers n w a b out).2.2
  obtain ⟨t,final,he,hh,hWords,hm,hCount,hi,ht⟩ := copyWordsProgram_correct
    (2*n*w) (freshBase n w a b out) out {args with pc := 0} rfl hArgs.1 hArgs.2.1 hArgs.2.2 (Or.inl hOutEnd)
  have hr := NLARealRegisterFrames.execute_keeps_large_reals copyWordsProgram 9 t {args with pc := 0} final
    (by rfl) he
  have hTail := ChainExecution.cons copyWordsProgram [] args final final t 0 he hh (ChainExecution.nil final)
  have hAll := ChainExecution.cons (program cropArguments) _ s args final 5 _ heArgs hhArgs hTail
  refine ⟨5+1+(t+1+0),final,hAll,by nlinarith only [ht],?_,?_,?_,?_⟩
  · ext r c
    have hIndex := NLARectangularTileGeometry.rectangular_index_lt n w r.val c.val r.isLt c.isLt
    have h0 := hWords (2*(r.val*w+c.val)) (by nlinarith only [hIndex])
    have h1 := hWords (2*(r.val*w+c.val)+1) (by nlinarith only [hIndex])
    rw [hmArgs] at h0 h1
    apply Complex.ext
    · simpa [NLADenseSkinnyTileInputs.readSkinny,NLAThinTileInputs.readLeft,
        NLARectangularTileGeometry.readCell,NLARectangularTileGeometry.address] using h0
    · simpa [NLADenseSkinnyTileInputs.readSkinny,NLAThinTileInputs.readLeft,
        NLARectangularTileGeometry.readCell,NLARectangularTileGeometry.address,Nat.add_assoc] using h1
  · intro x hx;exact (hm x hx).trans (congrFun hmArgs x)
  · intro i hi' hs;exact (hi i (by omega)).trans (hiArgs i hi' hs)
  · intro i hi';exact (hr i hi').trans (congrFun hrArgs i)

end NLADenseSkinnyFinish
