module

public import SpectralRegularisation.Implementation.UniformThinProductGridInvariantWork

@[expose] public section

noncomputable section
namespace NLAUniformThinProductFinish
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
open NLAUniformThinProductProgram NLAUniformThinProductSetup NLAUniformThinProductInitialization
open NLAUniformThinProductControl NLAUniformThinProductGridInvariant NLAUniformThinProductBlockGeometry
open NLAMatrixMemoryRefinement NLAThinProductBlocking

theorem zero_trace {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R)
    (n w a b out : ℕ) (s : MachineState) (h : RawInputs n w a b out s) (hz : s.indices 1617 = 0) :
    ∃ ticks final, ChainExecution (sources scheme 1) s ticks final ∧ ticks ≤ 8*n*n+11 ∧
      readMatrix final.memory out n = 0 ∧
      RawInputs n w a b out final ∧
      (∀ x, x < out ∨ out+2*n*n ≤ x → final.memory x = s.memory x) ∧
      (∀ i, 1630 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i = s.registers i) := by
  let args := run zeroArguments {s with pc := 0}
  obtain ⟨heArgs,hhArgs,hpArgs⟩ := program_correct zeroArguments {s with pc := 0} rfl
  have hArgs : args.indices 0 = 2*n*n ∧ args.indices 16 = out := by
    simp [args,zeroArguments,run,applyAssignment,value,destination,h.n_eq,h.output_eq,hz,Nat.mul_comm,Nat.mul_assoc]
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
    NLAMemoryZero.zeroProgram_correct (2*n*n) out {args with pc := 0} rfl hArgs.1 hArgs.2
  have hTail := ChainExecution.cons NLAMemoryZero.zeroProgram [] args final final t 0 he hh (ChainExecution.nil final)
  have hAll := ChainExecution.cons (program zeroArguments) _ s args final 4 _ heArgs hhArgs hTail
  have hRawFinal := hRawArgs.transfer (by intro i hlo hhi;exact hi i (by omega))
  refine ⟨4+1+(t+1+0),final,hAll,by nlinarith only [ht],?_,hRawFinal,?_,?_,?_⟩
  · exact readMatrix_zero final.memory out n hWords
  · intro x hx;exact (hm x hx).trans (congrFun hmArgs x)
  · intro i hi';exact (hi i (by omega)).trans (hiArgs i hi')
  · intro i hi';exact (hr i (by omega)).trans (congrFun hrArgs i)

theorem crop_trace {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R)
    (n w a b out : ℕ) (hw : 0 < w) (s : MachineState) (h : Caches n w a b out s) :
    ∃ ticks final, ChainExecution (sources scheme 10) s ticks final ∧ ticks ≤ 27*(n*n+1)+6 ∧
      readMatrix final.memory out n = readBlock s.memory (freshBase n w a b out) (paddedOrder n w) n 0 0 ∧
      (∀ x, x < out ∨ out+2*n*n ≤ x → final.memory x = s.memory x) ∧
      (∀ i, 1600 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i = s.registers i) := by
  let args := run cropArguments {s with pc := 0}
  obtain ⟨heArgs,hhArgs,hpArgs⟩ := program_correct cropArguments {s with pc := 0} rfl
  have hArgs : args.indices 0 = n ∧ args.indices 20 = paddedOrder n w ∧
      args.indices 16 = freshBase n w a b out ∧ args.indices 17 = out := by
    simp [args,cropArguments,run,applyAssignment,value,destination,h.n_eq,h.capacity,h.fresh,h.output_eq,h.zero]
  have hmArgs : args.memory = s.memory := run_memory _ _
  have hrArgs : args.registers = s.registers := run_reals _ _
  have hiArgs (i : ℕ) (hi : 1600 ≤ i) : args.indices i = s.indices i := by
    apply run_index_outside
    simp [cropArguments,destination]
    omega
  have hCover : n ≤ paddedOrder n w := blockCount_cover n w hw
  have hOutEnd := (NLAUniformThinProductGeometry.fresh_covers n w a b out).2.2
  obtain ⟨t,final,he,hh,ht,hValue,hm,hi,hr⟩ := gather_block_correct n (paddedOrder n w) (freshBase n w a b out) 0 0 out
    {args with pc := 0} hCover (Or.inl (by simpa using hOutEnd)) rfl hArgs.1 hArgs.2.1
      (by simpa using hArgs.2.2.1) hArgs.2.2.2
  rw [hmArgs] at hValue
  have hTail := ChainExecution.cons NLAMatrixBlockGather.blockGatherProgram [] args final final t 0 he hh (ChainExecution.nil final)
  have hAll := ChainExecution.cons (program cropArguments) _ s args final 4 _ heArgs hhArgs hTail
  refine ⟨4+1+(t+1+0),final,hAll,by omega,hValue,?_,?_,?_⟩
  · intro x hx;exact (hm x hx).trans (congrFun hmArgs x)
  · intro i hi';exact (hi i (by omega)).trans (hiArgs i hi')
  · intro i hi';exact (hr i (by omega)).trans (congrFun hrArgs i)

theorem completed_grid_crop {q R n w a b out : ℕ} {initial s : MachineState} (hw : 0 < w)
    (h : GridInvariant q R n w a b out (blockCount n w) 0 initial s) :
    readBlock s.memory (freshBase n w a b out) (paddedOrder n w) n 0 0 =
      NLAThinTileInputs.readLeft initial.memory a n w*NLAThinTileInputs.readRight initial.memory b n w := by
  have hTiles : ∀ u < blockCount n w, ∀ v < blockCount n w,
      readBlock s.memory (freshBase n w a b out) (paddedOrder n w) w u v =
        tileProduct (NLAThinTileInputs.readLeft initial.memory a n w) (NLAThinTileInputs.readRight initial.memory b n w) u v := by
    intro u hu v hv
    simpa only [hu,true_or,ite_true] using h.blocks u hu v hv
  have hPadded := all_tiles_determine_product n w (freshBase n w a b out) hw s.memory
    (NLAThinTileInputs.readLeft initial.memory a n w) (NLAThinTileInputs.readRight initial.memory b n w) hTiles
  have hCover : n ≤ paddedOrder n w := blockCount_cover n w hw
  ext r c
  have hEntry := hPadded ⟨r.val,by omega⟩ ⟨c.val,by omega⟩
  simpa only [NLAThinTileInputs.readMatrix_cell,readBlock_cell,Nat.zero_mul,Nat.zero_add,
    r.isLt,c.isLt,ite_true,dite_true] using hEntry

end NLAUniformThinProductFinish
