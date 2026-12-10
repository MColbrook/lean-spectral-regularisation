module

public import SpectralRegularisation.Implementation.BalancedRecoveryBackProgramWork

@[expose] public section

/-! Ordinary normalized factor words to original-variable factor words.
Every setup/cache/forward/cache/restore execution is derived and charged. -/
noncomputable section
set_option autoImplicit false
namespace NLABalancedRecoveryBackExecution
open Polynomial DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLABalancedRecoveryAffineCache NLABalancedRecoveryBackProgram

theorem backProgram_correct (radix m parentSource k source arena : ℕ) (hRadix : 2 ≤ radix)
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=k) (c : ℂ) (r : ℝ) (hr : 0<r)
    (hSeparate : source+2*(k+1) ≤ arena) (s : MachineState) (hpc : s.pc=0)
    (hm : s.indices 32000=m) (hParent : s.indices 32002=parentSource) (hk : s.indices 32009=k)
    (hSource : s.indices 16=source) (hArena : s.indices 17=arena)
    (hC : centre s=c) (hR : radius s=r) (hI : inverse s=r⁻¹)
    (hWords : ∀ i<k+1,NLAPolynomialDegree.readComplex s.memory source i=p.coeff i) :
    ∃ ticks final,execute (backProgram radix) ticks s=some final ∧ Halted (backProgram radix) final ∧
      ticks ≤ NLARootCirclePreparationExecution.preparationClock radix k+30 ∧
      final.indices 32000=m ∧ final.indices 32002=parentSource ∧ final.indices 16=arena ∧
      final.indices 17=NLARootCirclePreparationProgram.workspaceEnd radix k arena ∧
      final.indices 32003=NLARootCirclePreparationProgram.workspaceEnd radix k arena ∧
      (backPolynomial k c r p).Monic ∧ (backPolynomial k c r p).natDegree=k ∧
      (∀ i<k+1,NLAPolynomialDegree.readComplex final.memory arena i=(backPolynomial k c r p).coeff i) ∧
      centre final=c ∧ radius final=r ∧ inverse final=r⁻¹ ∧
      (∀ x,x<arena ∨ NLARootCirclePreparationProgram.workspaceEnd radix k arena ≤ x → final.memory x=s.memory x) ∧
      (∀ i,3610 ≤ i → i∉privateIndices → final.indices i=s.indices i) ∧
      (∀ i,6200 ≤ i → final.registers i=s.registers i) := by
  let a:=run setupAssignments {s with pc:=0}
  obtain ⟨ha48,ha47,haM,haS,haA,haMem,haReals⟩:=setup_values m parentSource k source arena s hm hParent hk hSource hArena
  obtain ⟨haRun,haHalt,_⟩:=program_correct setupAssignments {s with pc:=0} rfl
  let b:=transformed {a with pc:=0}
  obtain ⟨hbRun,hbHalt,hbMem,hbIdx,hbFrame⟩:=transformProgram_correct {a with pc:=0} rfl
  have haC : centre {a with pc:=0}=c := by change (⟨a.registers 6100,a.registers 6101⟩:ℂ)=c;rw [haReals];exact hC
  have haR : radius {a with pc:=0}=r := by change a.registers 6102=r;rw [haReals];exact hR
  have haI : inverse {a with pc:=0}=r⁻¹ := by change a.registers 6103=r⁻¹;rw [haReals];exact hI
  have hbC : centre b=-c*(r⁻¹:ℝ) := by rw [(cache_models {a with pc:=0}).1,haC,haI]
  have hbR : radius b=r⁻¹ := by rw [(cache_models {a with pc:=0}).2.1,haI]
  have hbM : b.indices 32000=k := by rw [hbIdx];exact haM
  have hbS : b.indices 32002=source := by rw [hbIdx];exact haS
  have hbA : b.indices 32003=arena := by rw [hbIdx];exact haA
  have hbWords : ∀ i<k+1,NLAPolynomialDegree.readComplex b.memory source i=p.coeff i := by
    intro i hi;rw [hbMem,haMem];exact hWords i hi
  obtain ⟨tf,v,hvRun,hvHalt,hvPC,hvClock,hv⟩:=
    NLARootCirclePreparationExecution.preparationProgram_correct radix k source arena hRadix p
      (-c*(r⁻¹:ℝ)) r⁻¹ (inv_pos.mpr hr) hp hd hSeparate {b with pc:=0} rfl hbM hbS hbA hbC hbR hbWords
  let w:=transformed {v with pc:=0}
  obtain ⟨hwRun,hwHalt,hwMem,hwIdx,hwFrame⟩:=transformProgram_correct {v with pc:=0} rfl
  have hv48 : v.indices 32048=m := by
    rw [hv.index_frame 32048 (by decide) (by decide),hbIdx];exact ha48
  have hv47 : v.indices 32047=parentSource := by
    rw [hv.index_frame 32047 (by decide) (by decide),hbIdx];exact ha47
  let z:=run restoreAssignments {w with pc:=0}
  have hw48 : w.indices 32048=m := by rw [hwIdx];exact hv48
  have hw47 : w.indices 32047=parentSource := by rw [hwIdx];exact hv47
  obtain ⟨hzM,hzP,hzMem,hzReals,hz16,hz17,hzA⟩:=restore_values m parentSource w hw48 hw47
  obtain ⟨hzRun,hzHalt,_⟩:=program_correct restoreAssignments {w with pc:=0} rfl
  have hTrace : ChainExecution (sources radix) s (6+1+(8+1+(tf+1+(8+1+(3+1+0)))) ) z := by
    exact ChainExecution.cons _ _ _ _ _ _ _ (by simpa [setupAssignments] using haRun) haHalt
      (ChainExecution.cons _ _ _ _ _ _ _ hbRun hbHalt
      (ChainExecution.cons _ _ _ _ _ _ _ hvRun hvHalt
      (ChainExecution.cons _ _ _ _ _ _ _ hwRun hwHalt
      (ChainExecution.cons _ _ _ _ _ _ _ (by simpa [restoreAssignments] using hzRun) hzHalt (ChainExecution.nil z)))))
  let final:MachineState:={z with pc:=size radix}
  have hRun:=back_trace_executes radix s z _ hTrace
  have hs0 : {s with pc:=0}=s := by rw [←hpc]
  rw [hs0] at hRun
  have hvC : centre v=-c*(r⁻¹:ℝ) := by
    change (⟨v.registers 6100,v.registers 6101⟩:ℂ)=_
    rw [hv.circle_frame 6100 (by simp),hv.circle_frame 6101 (by simp)];exact hbC
  have hvR : radius v=r⁻¹ := by change v.registers 6102=_;rw [hv.circle_frame 6102 (by simp)];exact hbR
  have hvI : inverse v=r := by change v.registers 6103=r;simpa using hv.inverse_radius
  have hwC : centre w=c := by
    rw [(cache_models {v with pc:=0}).1]
    change -centre v*(inverse v:ℂ)=c
    rw [hvC,hvI]
    calc
      -(-c*(r⁻¹:ℝ))*(r:ℂ)=c*((r⁻¹:ℝ)*(r:ℂ)) := by ring
      _=c := by rw [←Complex.ofReal_mul,inv_mul_cancel₀ (ne_of_gt hr)];simp
  have hwR : radius w=r := by rw [(cache_models {v with pc:=0}).2.1];exact hvI
  have hwI : inverse w=r⁻¹ := by rw [(cache_models {v with pc:=0}).2.2];exact hvR
  refine ⟨_,final,hRun,back_halted radix final rfl,?_,hzM,hzP,?_,?_,?_,hv.normal_monic,hv.normal_degree,?_,?_,?_,?_,?_,?_,?_⟩
  · omega
  · rw [hz16,hwIdx];exact hv.output_arg
  · rw [hz17,hwIdx];exact hv.frontier_arg
  · rw [hzA,hwIdx];exact hv.arena_arg
  · intro i hi;change NLAPolynomialDegree.readComplex z.memory arena i=_
    rw [hzMem,hwMem];exact hv.normal_words i hi
  · change (⟨z.registers 6100,z.registers 6101⟩:ℂ)=c;rw [hzReals];exact hwC
  · change z.registers 6102=r;rw [hzReals];exact hwR
  · change z.registers 6103=r⁻¹;rw [hzReals];exact hwI
  · intro x hx;change z.memory x=s.memory x
    rw [hzMem,hwMem,hv.memory_frame x hx,hbMem,haMem]
  · intro i hi hnot;change z.indices i=s.indices i
    have hnotRoot : i∉NLARootCirclePreparationData.indexScratch := by
      have hn:=hnot
      simp only [privateIndices,List.mem_append,not_or] at hn
      exact hn.1
    rw [assignment_frame restoreAssignments (Or.inr rfl) _ i hnot,hwIdx,
      hv.index_frame i hi hnotRoot,hbIdx,assignment_frame setupAssignments (Or.inl rfl) _ i hnot]
  · intro i hi;change z.registers i=s.registers i
    have hnot : i∉[6100,6101,6102,6103] := by simp only [List.mem_cons,List.not_mem_nil,or_false];omega
    rw [hzReals,hwFrame i (by omega) hnot,hv.real_frame i hi,hbFrame i (by omega) hnot,haReals]

end NLABalancedRecoveryBackExecution
end
