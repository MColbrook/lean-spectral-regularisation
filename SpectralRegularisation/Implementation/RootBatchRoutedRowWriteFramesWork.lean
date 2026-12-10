module

public import SpectralRegularisation.Implementation.RootBatchPhysicalFarRowWork
public import SpectralRegularisation.Implementation.RootBatchPhysicalNearRowWork
public import SpectralRegularisation.Implementation.RootBatchPoleWriteFramesWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence NLAOrdinaryComplexDotProgram NLAOrdinaryComplexDotInvariant NLAOrdinaryComplexDotExecution NLANodewiseQuotient
theorem far_row_writes (s : MachineState) (pc : s.pc=0) (z pole : ℂ)
    (zw : complexWord s.memory (s.indices 132750)=z) (pw : complexWord s.memory (poleRowAddr s)=pole)
    (zs : s.indices 132750+2≤s.indices 31) (ps : poleRowAddr s+2≤s.indices 31) (nz : z≠pole)
    (N T : ℝ) (n2 : 2≤N) (budget : (2*N)^4≤T) (far : ‖z-pole‖⁻¹≤4*T) (A B C D : ℝ)
    (rows : ∀ k : Fin 4, |s.memory (farProductAddr s k.val)-(![A,B,C,D] : Fin 4→ℝ) k|≤
      N*((T⁻¹)^8*(16*N*T)+2*(T⁻¹)^8)) :
    ∃ f,execute routedFarRow 55 s=some f ∧ Halted routedFarRow f ∧
      ‖complexWord f.memory (farOutputAddr s)-((((A-B:ℝ):ℂ)+((C+D:ℝ):ℂ)*Complex.I)/(z-pole))‖≤1/(1000000*N^4) ∧
      (∀ x,x≠s.indices 31 → x≠s.indices 31+1 → x≠farOutputAddr s → x≠farOutputAddr s+1 → f.memory x=s.memory x) := by
  obtain ⟨runA,hA,_⟩:=program_correct farRowArgs s pc
  let c:={run farRowArgs s with pc:=0}
  have h0:=far_row_config s
  have h : FarRowConfig s c:=⟨h0.first,h0.temp,h0.node,h0.pole,h0.out,h0.memory⟩
  obtain ⟨f,ex,hh,word,frame⟩:=off_pole_cell_full_frame c rfl z pole
    (by rw [h.node,h.memory];exact zw) (by rw [h.pole,h.memory];exact pw)
    (by rw [h.node,h.temp];exact zs) (by rw [h.pole,h.temp];exact ps) nz
  obtain ⟨g,go,endG,accuracy,_⟩:=measured_far_component c rfl z pole
    (by rw [h.node,h.memory];exact zw) (by rw [h.pole,h.memory];exact pw)
    (by rw [h.node,h.temp];exact zs) (by rw [h.pole,h.temp];exact ps) nz N T n2 budget far A B C D
    (fun k=>by unfold fourWord;rw [h.first,h.memory];exact rows k)
  have fg : f=g:=Option.some.inj (ex.symm.trans go);subst g
  rw [h.out] at accuracy
  refine ⟨_,NLABalancedRecoveryStageSequence.execute_sequence _ _ _ _ _ _ _ runA hA ex,
    NLABalancedRecoveryStageSequence.halted_sequence _ _ _ hh,accuracy,?_⟩
  intro x a1 a2 b1 b2
  exact (frame x (h.temp.symm ▸ a1) (h.temp.symm ▸ a2) (h.out.symm ▸ b1) (h.out.symm ▸ b2)).trans (congrFun h.memory x)
theorem near_row_writes (s : MachineState) (pc : s.pc=0) (z pole : ℂ)
    (zw : complexWord s.memory (s.indices 132750)=z) (pw : complexWord s.memory (poleRowAddr s)=pole)
    (zs : s.indices 132750+2≤s.indices 31) (ps : poleRowAddr s+2≤s.indices 31) (nz : z≠pole) :
    ∃ f,execute routedNearRow (18*s.indices 132755+59) s=some f ∧ Halted routedNearRow f ∧
      complexWord f.memory (farOutputAddr s)=nearRowSum s/(z-pole) ∧
      (∀ x,x≠s.indices 31 → x≠s.indices 31+1 → x≠farOutputAddr s → x≠farOutputAddr s+1 → f.memory x=s.memory x) := by
  obtain ⟨prep,h,_⟩:=program_correct nearRowArgs s pc
  let c:={run nearRowArgs s with pc:=0}
  have p0 : c.indices 0=s.indices 132755:=by simp [c,run,nearRowArgs,applyAssignment,destination,value]
  have p1 : c.indices 1=s.indices 132757:=by simp [c,run,nearRowArgs,applyAssignment,destination,value]
  have p15 : c.indices 15=exactRowAddr s:=by simp [c,run,nearRowArgs,applyAssignment,destination,value,exactRowAddr]
  have p16 : c.indices 16=s.indices 132756:=by simp [c,run,nearRowArgs,applyAssignment,destination,value]
  have p17 : c.indices 17=s.indices 31:=by simp [c,run,nearRowArgs,applyAssignment,destination,value]
  have zn : c.indices 132501=s.indices 132750:=by simp [c,run,nearRowArgs,applyAssignment,destination,value]
  have pn : c.indices 132502=poleRowAddr s:=by simp [c,run,nearRowArgs,applyAssignment,destination,value,poleRowAddr]
  have out : c.indices 132503=farOutputAddr s:=by simp [c,run,nearRowArgs,applyAssignment,destination,value,farOutputAddr]
  have mem : c.memory=s.memory:=run_memory _ _
  obtain ⟨f,ex,done,dot,keep⟩:=exact_selected_coordinate_full_frame c rfl z pole
    (by rw [zn,mem];exact zw) (by rw [pn,mem];exact pw) nz
    (by rw [zn,p17];exact zs) (by rw [pn,p17];exact ps)
  have vv : prefixValue c (c.indices 0)=nearRowSum s:=by unfold prefixValue nearRowSum;rw [p0,p1,p15,p16,mem]
  rw [out,vv] at dot
  have all:=execute_sequence _ _ _ _ _ _ _ prep h ex
  have tm : nearRowArgs.length+1+(18*c.indices 0+45)=18*s.indices 132755+59:=by rw [p0];change 13+1+_= _;omega
  rw [tm] at all
  refine ⟨_,all,halted_sequence _ _ _ done,dot,?_⟩
  intro x a1 a2 b1 b2
  exact (keep x (p17.symm ▸ a1) (p17.symm ▸ a2) (out.symm ▸ b1) (out.symm ▸ b2)).trans (congrFun mem x)
end NLARootBatch.Packed
end
