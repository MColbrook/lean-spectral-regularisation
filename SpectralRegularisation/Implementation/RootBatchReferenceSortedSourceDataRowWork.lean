module

public import SpectralRegularisation.Implementation.RootBatchReferenceSortedCofactorRowWork
public import SpectralRegularisation.Implementation.RootBatchReferenceSortedCofactorMeaningWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 20000
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootBatch.ReferencePrecision
  NLARootBatch.PrecisionGroups NLARootIndividualReference
/-- One physical sorted row of the original cofactor numerator matrix. The
right matrix is D.Q. The left matrix is D.S multiplied on the left by the
measured positive inverse basis-normalization factors. -/
theorem materialize_numerator_row {n r l F G : ℕ} (D : SourceData n r l) (left : Bool)
    (levels : Fin n→ℕ) (a : MachineState) (pc : a.pc=0) (i : Fin n)
    (view : SourceView n levels D.X₀ D.W₀ D.eigenvals F a) (inputs : NumeratorInputs D G a)
    (rank : a.indices 178101=i.val) (dim : a.indices 178100=n) (fresh : G≤a.indices 181214) :
    let orig:=sortedPermutation levels i
    let b:=2^orderedLevel levels i
    let width:=numeratorWidth left r l
    let dst:=a.indices 181214
    ∃ t f, execute (sortedNumeratorRow left) t a=some f ∧ Halted (sortedNumeratorRow left) f ∧
      t≤23*width+98+3*NLARootRealDyadicCount.ceiling (rowLength D.W₀ orig)+
        11*(Nat.clog 2 (orig.val+1)+Nat.clog 2 (b+1)) ∧
      (∀ j, j<width → NLAPolynomialDegree.readComplex f.memory dst j=scaledNumeratorEntry left D orig j) ∧
      (∀ x, x<dst ∨ dst+2*width≤x → f.memory x=a.memory x) ∧
      (⟨f.registers 171226,f.registers 171227⟩:ℂ)=
        (if left then star (D.eigenvals orig) else D.eigenvals orig) := by
  intro orig b width dst
  have sq (j : Fin n) : a.memory (a.indices 114003+2*j.val)=(rowLength (physicalW n a) j)^2 := by
    rw [view.physical_left];exact view.squares j
  obtain ⟨t,f,ex,hf,cost,words,mem,pole⟩:=sorted_numerator_row left levels a pc view.rows i rank dim sq
    ((numerator_source_span inputs left).trans fresh)
  have w := numerator_width inputs left
  refine ⟨t,f,ex,hf,?_,?_,?_,?_⟩
  · simpa only [w,view.physical_left] using cost
  · intro j hj
    have origword:=numerator_original_entry inputs left orig j hj
    have read:=words j (by simpa only [w] using hj)
    rw [origword,view.physical_left] at read
    exact read
  · intro x hx; exact mem x (by simpa only [w] using hx)
  · simpa only [view.physical_poles] using pole
end NLARootBatch.ReferenceTransport
end
