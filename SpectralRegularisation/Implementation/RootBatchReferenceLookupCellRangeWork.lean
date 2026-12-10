module

public import SpectralRegularisation.Implementation.RootBatchReferenceCellIntervalWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence

def nextCellKey:Program:=[.indexLiteral 190438 0 1,.indexAdd 190436 190360 190438 2,.literal 190438 1 3,.add 190361 190361 190438 4,.halt]
def nextKeyState (s:MachineState):MachineState:=
  { s with
    pc:=4
    indices:=Function.update (Function.update s.indices 190438 0) 190436 (s.indices 190360)
    registers:=Function.update (Function.update s.registers 190438 1) 190361 (s.registers 190361+1) }
theorem next_cell_key (s:MachineState) (pc:s.pc=0):
    ∃ f,execute nextCellKey 4 s=some f ∧ Halted nextCellKey f ∧ f.memory=s.memory ∧ f.indices 190436=s.indices 190360 ∧
      f.registers 190361=s.registers 190361+1 ∧
      (∀ k,k≠190438 → k≠190436 → f.indices k=s.indices k) ∧
      ∀ k,k≠190438 → k≠190361 → f.registers k=s.registers k:=by
  refine ⟨nextKeyState s,?_,rfl,rfl,?_,?_,?_,?_⟩
  · simp [execute,step,nextCellKey,nextKeyState,pc,Function.update_apply]
  · simp [nextKeyState]
  · simp [nextKeyState]
  · intro k h1 h2;simp [nextKeyState,Function.update_apply,h1,h2]
  · intro k h1 h2;simp [nextKeyState,Function.update_apply,h1,h2]

def findCellRange:=sequenceProgram seekCellKey (sequenceProgram nextCellKey seekCellKey)
theorem find_cell_range (a:MachineState) (pc:a.pc=0) (H n:ℕ) (keys:ℕ→ℝ) (v:ℤ) (code:a.registers 190361=v)
    (depth:a.indices 180012=H) (size:a.indices 190365=2^H) (heap:HeapKeys H (a.indices 190362) keys a.memory)
    (sorted:Monotone keys) (sentinel:n<2^H) (last:(v:ℝ)+1≤keys n) (integer:∀ i:ℕ, i<n → ∃ m:ℤ,keys i=m):
    ∃ t f,execute findCellRange t a=some f ∧ Halted findCellRange f ∧ t≤16*H+22 ∧ f.memory=a.memory ∧
      f.indices 190436≤f.indices 190360 ∧ f.indices 190360≤n ∧
      (∀ i:ℕ, i<n → (f.indices 190436 ≤ i ∧ i<f.indices 190360 ↔ keys i=(v:ℝ))) ∧
      (∀ k,k∉heapChanges → k≠190438 → k≠190436 → f.indices k=a.indices k) ∧
      ∀ k,k≠190363 → k≠190438 → k≠190361 → f.registers k=a.registers k:=by
  obtain ⟨u,b,first,hb,up,mem,low,_,_,_,ix,rx⟩:=lookup_cell_key a pc H keys depth size heap sorted
  obtain ⟨c,adjust,hc,cm,save,new,ci,cr⟩:=next_cell_key {b with pc:=0} rfl
  let e:={c with pc:=0}
  have em:e.memory=a.memory:=cm.trans mem
  have d(j:ℕ)(good:j∉heapChanges)(j1:j≠190438)(j2:j≠190436):e.indices j=a.indices j:=
    (ci j j1 j2).trans (ix j good)
  have h:HeapKeys H (e.indices 190362) keys e.memory:=by rw [d _ (by decide) (by decide) (by decide),em];exact heap
  obtain ⟨w,f,second,hf,wp,fm,hi,_,_,_,fi,fr⟩:=lookup_cell_key e rfl H keys
    ((d _ (by decide) (by decide) (by decide)).trans depth) ((d _ (by decide) (by decide) (by decide)).trans size) h sorted
  have word:e.registers 190361=(v:ℝ)+1:=new.trans (congrArg (·+1) ((rx _ (by decide)).trans code))
  have l:f.indices 190436=lowerPosition keys (v:ℝ) H 0:=by rw [fi _ (by decide)];exact save.trans (low.trans (by rw [code]))
  have r:f.indices 190360=lowerPosition keys ((v:ℝ)+1) H 0:=by rw [hi,word]
  obtain ⟨ab,bn,range⟩:=integral_cell_interval keys v H n sorted sentinel last integer
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ first hb (execute_sequence _ _ _ _ _ _ _ adjust hc second),
    halted_sequence _ _ _ (halted_sequence _ _ _ hf),?_,fm.trans em,?_,?_,?_,?_,?_⟩
  · change u+1+(4+1+w)≤_;omega
  · change f.indices 190436≤f.indices 190360;rw [l,r];exact ab
  · change f.indices 190360≤n;rw [r];exact bn
  · intro i il;change (_ ∧ _ ↔ _);change f.indices 190436 ≤ i ∧ i<f.indices 190360 ↔ keys i=v
    rw [l,r];exact range i il
  · intro k good k1 k2;exact (fi k good).trans (d k good k1 k2)
  · intro k k0 k1 k2;exact (fr k k0).trans ((cr k k1 k2).trans (rx k k0))
end NLARootBatch.MomentGeometry
end
