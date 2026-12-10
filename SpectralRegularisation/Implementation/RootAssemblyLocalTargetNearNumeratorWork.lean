module

public import SpectralRegularisation.Implementation.RootAssemblyMomentStoreLowFactorsWork
public import SpectralRegularisation.Implementation.OrdinaryComplexDotExecutionWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 14000
namespace NLARootBatch.LocalTarget
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence
open NLAOrdinaryComplexDotProgram NLAOrdinaryComplexDotInvariant NLAOrdinaryComplexDotExecution
open NLARootBatch.MomentConstruction NLAPolynomialDegree
def nearDotArgs(side:Bool):List Assignment:=[
  .literal 193180 0,.literal 193181 2,.add 0 (lowSlotBase side) 193180,.add 1 180000 193180,
  .mul 193182 190566 0,.mul 193182 193182 193181,.add 15 (lowSlotBase side+1) 193182,
  .mul 193183 190453 193181,.add 16 (lowSlotBase side+4) 193183,.add 17 31 193180,
  .add 193184 31 193180,.add 31 31 193181]
def nearNumerator(side:Bool):=sequenceProgram (program (nearDotArgs side)) dotProgram
theorem read_offset(a:ℕ→ℝ)(p off j:ℕ):
    NLAPolynomialDegree.readComplex a (p+2*off) j=NLAPolynomialDegree.readComplex a p (off+j):=by
  apply Complex.ext <;> simp only [NLAPolynomialDegree.readComplex] <;> congr 1 <;> ring
theorem near_numerator (side:Bool)(a:MachineState)(pc:a.pc=0)(n r low target:ℕ)
    (dim:a.indices 180000=n)(rank:a.indices (lowSlotBase side)=r)
    (src:a.indices 190566=low)(tgt:a.indices 190453=target):
    ∃ f,execute (nearNumerator side) (18*r+25) a=some f ∧ Halted (nearNumerator side) f ∧
      f.indices 193184=a.indices 31 ∧ f.indices 31=a.indices 31+2 ∧
      NLAPolynomialDegree.readComplex f.memory (a.indices 31) 0=
        ∑ j∈Finset.range r,NLAPolynomialDegree.readComplex a.memory (a.indices (lowSlotBase side+1)) (low*r+j)*
          NLAPolynomialDegree.readComplex a.memory (a.indices (lowSlotBase side+4)) (j*n+target) ∧
      (∀ z,z≠a.indices 31 → z≠a.indices 31+1 → f.memory z=a.memory z) ∧
      (∀ k,18≤k → k≠31 → (k<193180 ∨ 193184<k) → f.indices k=a.indices k) ∧
      ∀ k,8≤k → f.registers k=a.registers k:=by
  have init:=program_correct (nearDotArgs side) a pc
  let c:MachineState:={run (nearDotArgs side) a with pc:=0}
  have cfg:c.indices 0=r ∧ c.indices 1=n ∧ c.indices 15=a.indices (lowSlotBase side+1)+2*(low*r) ∧
      c.indices 16=a.indices (lowSlotBase side+4)+2*target ∧ c.indices 17=a.indices 31 ∧
      c.indices 193184=a.indices 31 ∧ c.indices 31=a.indices 31+2:=by
    cases side <;> simp [lowSlotBase] at rank <;> simp [c,nearDotArgs,lowSlotBase,run,applyAssignment,destination,value,rank,dim,src,tgt,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
  have cm:c.memory=a.memory:=run_memory _ _
  generalize ce:c=d at cfg cm
  have dp:d.pc=0:=by rw [←ce]
  obtain ⟨f,go,hf,_,word,mem,ix,re⟩:=dotProgram_correct d dp
  obtain ⟨num,w,u,v,out,copy,front⟩:=cfg
  have go':execute dotProgram (18*r+12) c=some f:=by rw [ce,←num];exact go
  have gr:=execute_sequence _ _ _ _ _ _ _ init.1 init.2.1 go'
  refine ⟨_,?_,halted_sequence _ _ _ hf,(ix _ (by decide)).trans copy,(ix _ (by decide)).trans front,?_,?_,?_,?_⟩
  · rw [show 18*r+25=12+1+(18*r+12) by omega];exact gr
  · change NLAPolynomialDegree.readComplex f.memory _ 0=_
    rw [←out,word,prefixValue,num,u,v,w,cm];apply Finset.sum_congr rfl;intro j hj
    rw [read_offset,read_offset];simp only [Nat.mul_comm n j,Nat.add_comm target]
  · intro z h h';exact (mem z (by rw [out];omega)).trans (congrFun cm z)
  · intro k lo nf apart
    apply (ix k (by omega)).trans;rw [←ce];apply run_index_outside (nearDotArgs side) a k
    intro op m eq;have avoids:k∉(nearDotArgs side).map destination:=by
      simp [nearDotArgs,destination];omega
    exact avoids (List.mem_map.mpr ⟨op,m,eq.symm⟩)
  · intro k lo;exact (re k lo).trans (by rw [←ce];exact congrFun (run_reals (nearDotArgs side) a) k)
end NLARootBatch.LocalTarget
end
