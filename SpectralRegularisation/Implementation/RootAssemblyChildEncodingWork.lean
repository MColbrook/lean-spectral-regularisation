module


public import SpectralRegularisation.Implementation.RootAssemblyStoredChildWork
public import SpectralRegularisation.Implementation.RootManuscriptInitializationWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyChildEncoding
open DeterministicSpectralRegularisation NLAMatrixMemoryRefinement NLARootManuscriptInitialization

/-- Every input word, including the two header words, agrees with the public initialState
at the translated address. The proof uses the paper's row-major complex array convention. -/
theorem agrees (d base : ℕ) (A : CMatrix d) (delta : ℝ) (memory : ℕ→ℝ)
    (hd : memory base=(d:ℝ)) (he : memory (base+1)=delta) (hm : readMatrix memory (base+2) d=A) :
    ∀ k,k<2*(d*d)+2 → memory (base+k)=(initialState d A delta).memory k := by
  intro k hk
  rcases k with _|k
  · simpa [initialState] using hd
  rcases k with _|k
  · simpa [initialState] using he
  have dpos : 0<d := by
    by_contra! hz
    have zd : d=0 := by omega
    rw [zd] at hk
    omega
  have qlt : k/2<d*d := by omega
  let i : Fin d := ⟨(k/2)/d,(Nat.div_lt_iff_lt_mul dpos).mpr qlt⟩
  let j : Fin d := ⟨(k/2)%d,Nat.mod_lt _ dpos⟩
  have row : i.val*d+j.val=k/2 := by
    change k/2/d*d+k/2%d=k/2
    rw [Nat.mul_comm (k/2/d) d,Nat.add_comm]
    exact Nat.mod_add_div _ _
  have par : k=2*(k/2)+k%2 := (Nat.div_add_mod k 2).symm
  have word:=congrFun (congrFun hm i) j
  rw [NLARootSeedDualRowsMeaning.readMatrix_entry] at word
  by_cases h : k%2=0
  · have hi : k+1+1=2+2*(i.val*d+j.val) := by omega
    have w:=congrArg Complex.re word
    change memory (base+2+2*(i.val*d+j.val))=(A i j).re at w
    rw [hi,initialState_memory_re A delta i j]
    simpa only [Nat.add_assoc] using w
  · have hpos : k%2=1 := by omega
    have hi : k+1+1=3+2*(i.val*d+j.val) := by omega
    have w:=congrArg Complex.im word
    change memory (base+2+2*(i.val*d+j.val)+1)=(A i j).im at w
    rw [hi,initialState_memory_im A delta i j]
    convert w using 2 <;> ring

end NLARootAssemblyChildEncoding
end
