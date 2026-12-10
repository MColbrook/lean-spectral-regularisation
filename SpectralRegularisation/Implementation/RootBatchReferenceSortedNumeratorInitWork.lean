module

public import SpectralRegularisation.Implementation.RootBatchReferenceSortedNumeratorCursorWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootBatch.PrecisionGroups
  NLARootIndividualReference NLARootBatch.ReferencePrecision NLABalancedRecoveryStageSequence NLANaturalIndexCode

theorem initialize_numerator_cursor {n r l F G start count : ℕ} {D : SourceData n r l}
    {levels : Fin n→ℕ} (left : Bool) (s : MachineState) (pc : s.pc=0)
    (dim : s.indices 178100=n) (first : s.indices 133024=start) (size : s.indices 133022=count)
    (stop : s.indices 133021=start+count) (view : SourceView n levels D.X₀ D.W₀ D.eigenvals F s)
    (inputs : NumeratorInputs D G s) :
    let matrix:=s.indices 31
    let poles:=matrix+2*(count*numeratorWidth left r l)
    ∃ f, execute (program (numeratorBlockLayout left)) 12 s=some f ∧
      Halted (program (numeratorBlockLayout left)) f ∧
      NumeratorCursor left D levels F G start count matrix poles 0 s.memory {f with pc:=0} := by
  intro matrix poles
  obtain ⟨f,ex,hf,h⟩:=allocate_numerator_block left s pc
  have w:=numerator_width inputs left
  have np : f.indices 181231=poles:=by
    rw [h.poles,size,w];dsimp [poles,matrix];ring
  have top : f.indices 31=poles+2*count:=by rw [h.limit,np,size]
  have lv : F≤f.indices 31:=by have v:=view.live;rw [top];dsimp [poles,matrix];omega
  have view2 : SourceView n levels D.X₀ D.W₀ D.eigenvals F {f with pc:=0} := by
    apply view.transport (g:={f with pc:=0}) lv (fun x _=>congrFun h.memory x)
    intro k low
    simp only [List.mem_cons,List.not_mem_nil,or_false] at low
    rcases low with rfl|rfl|rfl|rfl|rfl <;> exact h.ports _ (by decide)
  have input2 : NumeratorInputs D G {f with pc:=0} := by
    apply inputs.transport (g:={f with pc:=0}) (fun x _=>congrFun h.memory x)
    intro k low
    simp only [List.mem_cons,List.not_mem_nil,or_false] at low
    rcases low with rfl|rfl|rfl|rfl <;> exact h.ports _ (by decide)
  refine ⟨f,ex,hf,⟨rfl,(h.ports _ (by decide)).trans dim,by simpa only [Nat.add_zero] using h.rank.trans first,
    (h.ports _ (by decide)).trans stop,h.base,np,?_,?_,?_,h.one,h.two,top,view2,input2,?_,?_⟩⟩
  · simpa only [Nat.zero_mul,Nat.mul_zero,Nat.add_zero] using h.cursor
  · simpa only [Nat.mul_zero,Nat.add_zero] using h.pole_cursor.trans np
  · exact h.stride.trans (congrArg (2*·) w)
  · constructor <;> intro u hu <;> omega
  · intro x hx;exact congrFun h.memory x
end NLARootBatch.ReferenceTransport
end
