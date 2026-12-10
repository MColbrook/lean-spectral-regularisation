module

public import SpectralRegularisation.Implementation.RootAssemblyMomentGramCacheAdjointWork
public import SpectralRegularisation.Implementation.ZeroWordArrayWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence

def tailClearArgs (left:Bool):List Assignment:=[.literal 186229 0,.literal 186228 2,
  .add 186224 180000 186229,.add 186225 (gramRBank left) 186229,
  .sub 186220 180000 185150,.sub 186221 186220 186228,.add 186221 186228 186221,
  .mul 186226 180000 185150,.add 186226 186226 185150,.mul 186226 186226 186228,.add 186227 186225 186226,
  .mul 186226 180000 186228,.add 186223 31 186226,.add 16 186223 186229,
  .mul 0 186221 186221,.mul 0 186228 0,.add 31 186223 0]
def clearGramTail (left:Bool):=sequenceProgram (program (tailClearArgs left)) NLAZeroWordArray.zeroProgram

/-- Stage both original pointers and physically clear the padded trailing square, with two words per original dimension of separation for the strided copy. -/
theorem clear_gram_tail (left:Bool) (s:MachineState) (pc:s.pc=0) (n d:ℕ)
    (N:s.indices 180000=n) (D:s.indices 185150=d):
    let q:=n-d
    let m:=2+(q-2)
    let dest:=s.indices 31+2*n
    ∃ t f,execute (clearGramTail left) t s=some f ∧ Halted (clearGramTail left) f ∧ t≤8*(m*m)+23 ∧
      f.indices 186220=q ∧ f.indices 186221=m ∧ f.indices 186223=dest ∧ f.indices 186224=n ∧
      f.indices 186225=s.indices (gramRBank left) ∧ f.indices 186227=s.indices (gramRBank left)+2*(d*n+d) ∧
      f.indices 31=dest+2*(m*m) ∧ (∀ i<2*(m*m),f.memory (dest+i)=0) ∧
      (∀ x,x<dest → f.memory x=s.memory x) ∧
      (∀ i:ℕ, 178000 ≤ i → i < 186220 ∨ 186229 < i → f.indices i=s.indices i) ∧
      (∀ i:ℕ, 178000 ≤ i → f.registers i=s.registers i):=by
  intro q m dest
  let a:=run (tailClearArgs left) s
  let c:MachineState:={a with pc:=0}
  have ports:c.indices 0=2*(m*m) ∧ c.indices 16=dest ∧ c.indices 186220=q ∧ c.indices 186221=m ∧
      c.indices 186223=dest ∧ c.indices 186224=n ∧ c.indices 186225=s.indices (gramRBank left) ∧
      c.indices 186227=s.indices (gramRBank left)+2*(d*n+d) ∧ c.indices 31=dest+2*(m*m):=by
    cases left <;> simp [c,a,run,tailClearArgs,gramRBank,applyAssignment,destination,value,Function.update,N,D,q,m,dest,Nat.mul_comm]
  obtain ⟨cnt,destinationWord,Q,M,O,ns,rs,src,top⟩:=ports
  obtain ⟨u,g,clear,hg,_,zeros,mem,_,ix,regs,time⟩:=NLAZeroWordArray.zeroProgram_correct _ _ c rfl cnt destinationWord
  obtain ⟨go,hh,_⟩:=program_correct (tailClearArgs left) s pc
  have old:c.memory=s.memory:=run_memory (tailClearArgs left) s
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ go hh clear,halted_sequence _ _ _ hg,?_,
    (ix _ (by decide)).trans Q,(ix _ (by decide)).trans M,(ix _ (by decide)).trans O,
    (ix _ (by decide)).trans ns,(ix _ (by decide)).trans rs,(ix _ (by decide)).trans src,(ix _ (by decide)).trans top,
    zeros,fun x hx=>(mem x (Or.inl hx)).trans (congrFun old x),?_,?_⟩
  · change 17+1+u≤_;omega
  · intro i high outside
    apply (ix i (by omega)).trans
    change (run (tailClearArgs left) s).indices i=s.indices i
    apply run_index_outside;intro z hz eq
    have out:i∉(tailClearArgs left).map destination:=by simp [tailClearArgs,destination];omega
    exact out (List.mem_map.mpr ⟨z,hz,eq.symm⟩)
  · intro i hi;exact (regs i (by omega)).trans (congrFun (run_reals (tailClearArgs left) s) i)
end NLARootBatch.MomentConstruction
end
