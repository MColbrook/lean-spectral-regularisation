module

public import SpectralRegularisation.Implementation.RootTerminalSourceNominalsWork
public import SpectralRegularisation.Implementation.IndividualAllocatedDirectionsCoordinateTailWork

@[expose] public section

/-! Fresh-buffer copies put the two computed terminal vectors into the
ordinary four-product coordinate-floor ABI. -/
noncomputable section
set_option autoImplicit false
namespace NLARootTerminalAdjust
open DeterministicSpectralRegularisation NLAUniformMatrixScheduler NLANaturalIndexCode NLAIndividualMatrixVector
  NLAIndividualAllocatedDirectionsExecution NLAIndividualAllocatedDirectionsProgram NLAIndividualAllocatedDirectionsState

def savedSlot (b : Bool) := if b then 129028 else 129029
def vectorSlot (b : Bool) := if b then 110010 else 110011
def offset (b : Bool) : Fin 6 := if b then 0 else 1
def copyKernels (b : Bool) := [program (copySetup (savedSlot b) (vectorSlot b) 110007),copyWordsProgram]

theorem copy_nominal (b : Bool) {initial cur : MachineState} (h : Persistent initial cur)
    (srcSpan : initial.indices (savedSlot b)+2*initial.indices 0 ≤ initial.indices 31) :
    let n:=initial.indices 0
    let src:=initial.indices (savedSlot b)
    let out:=vectorBase initial (offset b).val
    ∃ t f,ChainExecution (copyKernels b) cur t f ∧ t ≤ 12*n+11 ∧ Persistent initial f ∧
      readVector n f.memory out=readVector n initial.memory src ∧
      ∀ k,k<out ∨ out+2*n ≤ k → f.memory k=cur.memory k := by
  intro n src out
  have sv : cur.indices (savedSlot b)=src:=h.high _ (by cases b <;> decide) (Or.inr (by cases b <;> decide))
  have ov : cur.indices (vectorSlot b)=out := by
    cases b
    · exact h.parameters.vector_base (1 : Fin 6)
    · exact h.parameters.vector_base (0 : Fin 6)
  have count : cur.indices 110007=2*n:=h.parameters.dimensions.2.2.2.2
  have st:=vector_fresh_span initial (offset b)
  obtain ⟨t,f,er,cost,hf,words,mem⟩:=copy_stage h (savedSlot b) (vectorSlot b) 110007
    (by cases b <;> decide) (by cases b <;> decide)
    (Or.inr (by rw [ov,sv,count];exact srcSpan.trans st.1))
    (ov ▸ st.1) (by rw [ov,count];exact st.2)
  rw [count] at cost words mem
  rw [ov,sv] at words
  rw [ov] at mem
  refine ⟨t,f,er,by omega,hf,?_,mem⟩
  funext i
  have a:=words (2*i.val) (by have:=i.isLt;omega)
  have z:=words (2*i.val+1) (by have:=i.isLt;omega)
  change NLAPolynomialDegree.readComplex f.memory out i.val=NLAPolynomialDegree.readComplex initial.memory src i.val
  apply Complex.ext
  · exact a.trans (h.memory _ (Or.inl (by have:=i.isLt;change src+2*n ≤ _ at srcSpan;omega)))
  · simpa only [NLAPolynomialDegree.readComplex,Nat.add_assoc] using z.trans (h.memory _ (Or.inl (by have:=i.isLt;change src+2*n ≤ _ at srcSpan;omega)))

def bothCopies := copyKernels true++copyKernels false

theorem copy_both {initial cur : MachineState} (h : Persistent initial cur)
    (left : initial.indices 129028+2*initial.indices 0 ≤ initial.indices 31)
    (right : initial.indices 129029+2*initial.indices 0 ≤ initial.indices 31) :
    let n:=initial.indices 0
    ∃ t f,ChainExecution bothCopies cur t f ∧ t ≤ 24*n+22 ∧ Persistent initial f ∧
      readVector n f.memory (vectorBase initial 0)=readVector n initial.memory (initial.indices 129028) ∧
      readVector n f.memory (vectorBase initial 1)=readVector n initial.memory (initial.indices 129029) ∧
      ∀ k,k<vectorBase initial 0 → f.memory k=cur.memory k := by
  intro n
  obtain ⟨a,u,ea,ca,pu,wu,mu⟩:=copy_nominal true h left
  obtain ⟨b,v,eb,cb,pv,wv,mv⟩:=copy_nominal false pu right
  change ∀ k,k<vectorBase initial 0 ∨ vectorBase initial 0+2*n ≤ k→u.memory k=cur.memory k at mu
  change ∀ k,k<vectorBase initial 1 ∨ vectorBase initial 1+2*n ≤ k→v.memory k=u.memory k at mv
  have vu:=vector_prefix n (vectorBase initial 0) (vectorBase initial 1) u.memory v.memory
    (vector_end_before initial (by decide : 0+1 ≤ 1)) (fun k hk=>mv k (Or.inl hk))
  refine ⟨a+b,v,NLARootSeedTriangularJoin.chain_append ea _ _ _ eb,by omega,pv,vu.trans wu,wv,?_⟩
  intro k hk
  exact (mv k (Or.inl (hk.trans_le (vector_base_mono initial (by decide : 0 ≤ 1))))).trans (mu k (Or.inl hk))
end NLARootTerminalAdjust
end
