module

public import SpectralRegularisation.Implementation.RootAssemblyMomentPairBlockPrefixWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation
variable {a f:MachineState}{n q beta:ℕ}{U X:ℕ→ℕ→ℂ}
theorem MomentBlockPrefix.headers (w:MomentBlockPrefix a n q U X beta f):
    f.indices 192408=a.indices 192408 ∧ f.indices 192101=a.indices 192101 ∧
    f.indices 192100=a.indices 192100 ∧ momentRowOffset f=momentRowOffset a ∧
    coarseMomentFeatureId f=momentColOffset a+beta:=by
  have same (i:ℕ)(hi:i∈[192408,192101,192100,190345,192407,190436,192400,192401]):f.indices i=a.indices i:=by
    have good:∀k∈[192408,192101,192100,190345,192407,190436,192400,192401],
       pairMomentIndexPrivate (some k)=false ∧ k∉[192405,192406,192430,192431]:=by decide +kernel
    exact w.indices i (good i hi).1 (good i hi).2
  refine ⟨same _ (by decide),same _ (by decide),same _ (by decide),?_,?_⟩
  · simp only [momentRowOffset,same 190345 (by decide),same 192407 (by decide),same 190436 (by decide),same 192408 (by decide)]
  · simp only [momentColOffset,coarseMomentFeatureId,same 192400 (by decide),same 192407 (by decide),same 192401 (by decide),
    same 192408 (by decide),w.count]

theorem MomentBlockPrefix.address (w:MomentBlockPrefix a n q U X beta f)(j:ℕ):
    momentColumnAddress f j=momentBlockAddress a j beta:=by
  obtain ⟨_,dim,base,row,col⟩:=w.headers
  rw [moment_column_address,moment_block_address]
  change f.indices 192100+2*((momentRowOffset f+j)*f.indices 192101+coarseMomentFeatureId f)=_
  rw [base,row,dim,col]

theorem MomentBlockPrefix.pc (v:MomentBlockPrefix a n q U X beta f)(pc:ℕ):MomentBlockPrefix a n q U X beta {f with pc:=pc}:=
  ⟨v.count,v.front,v.indices,v.registers,v.outside,v.retained,v.done⟩
end NLARootBatch.MomentConstruction
end
