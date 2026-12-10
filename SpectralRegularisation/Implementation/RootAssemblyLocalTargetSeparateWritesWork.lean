module

public import SpectralRegularisation.Implementation.RootAssemblyMomentSpatialPricedScanWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.LocalTarget
open DeterministicSpectralRegularisation NLAPolynomialDegree
/-- Exact writes to an indexed set of complex values, with an old-memory frame
for every word outside its real and imaginary destinations. -/
structure Writes {ι:Type} (atWord:ι→ℕ) (value:ι→ℂ) (active:ι→Prop) (a f:MachineState):Prop where
  done:∀ i,active i → NLAPolynomialDegree.readComplex f.memory (atWord i) 0=value i
  outside:∀ z,(∀ i, active i → z≠atWord i ∧ z≠atWord i+1) → f.memory z=a.memory z
theorem Writes.empty {ι:Type}(p:ι→ℕ)(v:ι→ℂ)(a:MachineState):
    Writes p v (fun _=>False) a a:=⟨fun _ h=>h.elim,fun _ _=>rfl⟩
theorem Writes.byMemory {ι:Type}{p:ι→ℕ}{v:ι→ℂ}{A:ι→Prop}{a a' f f':MachineState}
    (old:a'.memory=a.memory)(new:f'.memory=f.memory)(h:Writes p v A a f):Writes p v A a' f':=by
  constructor
  · intro i hi;rw [new];exact h.done i hi
  · intro z safe;rw [new,old];exact h.outside z safe
theorem Writes.join {ι:Type}{p:ι→ℕ}{v:ι→ℂ}{A B C:ι→Prop}{a f g:MachineState}
    (h:Writes p v A a f)(step:Writes p v B f g)(cover:∀ i,C i ↔ A i ∨ B i)
    (apart:∀ i j,A i → B j → p i+2≤p j ∨ p j+2≤p i):Writes p v C a g:=by
  constructor
  · intro i hi;rcases (cover i).mp hi with old|now
    · have re:g.memory (p i)=f.memory (p i):=step.outside _ (fun j hj=>by have:=apart i j old hj;omega)
      have im:g.memory (p i+1)=f.memory (p i+1):=step.outside _ (fun j hj=>by have:=apart i j old hj;omega)
      have val:=h.done i old
      simpa only [NLAPolynomialDegree.readComplex,Nat.mul_zero,Nat.add_zero,re,im] using val
    · exact step.done i now
  · intro z safe
    exact (step.outside z (fun i hi=>safe i ((cover i).mpr (Or.inr hi)))).trans
      (h.outside z (fun i hi=>safe i ((cover i).mpr (Or.inl hi))))
theorem Writes.mono {ι:Type}{p:ι→ℕ}{v:ι→ℂ}{A B:ι→Prop}{a f:MachineState}
    (equiv:∀ i,A i↔B i)(h:Writes p v A a f):Writes p v B a f:=by
  exact ⟨fun i hi=>h.done i ((equiv i).mpr hi),fun z safe=>h.outside z (fun i hi=>safe i ((equiv i).mp hi))⟩
end NLARootBatch.LocalTarget
end
