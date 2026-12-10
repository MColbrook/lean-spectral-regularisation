module


public import SpectralRegularisation.Implementation.RootAssemblyCoordinateOuterWork
public import SpectralRegularisation.Implementation.RootAssemblyCoordinateInvariantWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyCoordinateDriver
open DeterministicSpectralRegularisation NLARootSeedPhysicalGramParameters NLARootSeedPhysicalGramVector
  NLARootSeedPhysicalGramMath NLARootSeedGramSchmidt NLARootSeedPhysicalGramNormalize
  NLARootAssemblyCoordinateRound NLARootAssemblyCoordinateOuter NLARootAssemblyCoordinateInvariant
open scoped Classical

def charge (n : ℕ) := (44*n+28)*n+147*n+282

structure Current (n source output reference residual frontier p b k : ℕ)
    (F f : Fin n → E n) (c : Fin n → ℂ) (s : MachineState) : Prop
    extends Parameters n source output reference residual frontier s where
  pc : s.pc=0
  counter : s.indices 92010=b
  coordinate : s.indices 150000=k
  scalars : ∀ i,c i≠0
  source_columns : ∀ i : Fin n,matrixColumn n source s.memory i=f i
  previous : ∀ i : Fin n,i.val<b → outputColumn n output s.memory i=scaledGram f c i
  good : Good p F f b k

structure Frame (source frontier : ℕ) (s o : MachineState) : Prop where
  memory : ∀ a,a<source ∨ frontier≤a → o.memory a=s.memory a
  indices : ∀ i : ℕ, 150001 ≤ i → o.indices i=s.indices i
  reals : ∀ i : ℕ, 200 ≤ i → o.registers i=s.registers i

theorem step (n source output reference residual frontier p b r : ℕ)
    (F f : Fin n → E n) (c : Fin n → ℂ) (s : MachineState)
    (cur : Current n source output reference residual frontier p b r F f c s)
    (hb : b<n) (hr : r<n) :
    ∃ t m b' d,execute loop t s=some m ∧ t≤charge n ∧
      Current n source output reference residual frontier p b' (r+1) F
        (candidate f ⟨b,hb⟩ ⟨r,hr⟩) d m ∧ Frame source frontier s m := by
  classical
  let j : Fin n := ⟨b,hb⟩
  let k : Fin n := ⟨r,hr⟩
  obtain ⟨v,o,ex,hh,hv,rr⟩ := one_round n source output reference residual frontier
    f c j k cur.scalars s cur.pc cur.toParameters cur.counter cur.coordinate cur.source_columns cur.previous
  have run:=iteration s o cur.pc (by rw [cur.coordinate,cur.count];exact hr) (by rw [cur.counter,cur.count];exact hb) v ex hh
  have pm : Parameters n source output reference residual frontier (reset o) := by
    apply rr.toParameters.transfer
    intro i hi
    simp [fixedIndices] at hi
    rcases hi with h|h|h|h|h|h|h|h|h|h <;> subst i <;> simp [reset]
  have co : (reset o).indices 150000=r+1 := by simp [reset,rr.one,rr.indices 150000 le_rfl,cur.coordinate]
  have frm : Frame source frontier s (reset o) := by
    refine ⟨rr.memory,?_,rr.reals⟩
    intro i hi
    have h0 : i≠92010 := by omega
    have h1 : i≠150000 := by omega
    simpa [reset,h0,h1] using rr.indices i (by omega)
  have hcost : v+5≤charge n := by
    have m:=Nat.mul_le_mul_left (44*n+28) (le_of_lt hb)
    change v≤(44*n+28)*b+147*n+277 at hv
    unfold charge;omega
  have cov (i : Fin n) (hi : i.val<b) : scaledGram (candidate f j k) c i=scaledGram f c i :=
    NLARootAssemblyCoordinatePrefix.scaled_before_write f c j i _ hi
  by_cases inside : coord k ∈ span f b
  · have yes : EuclideanSpace.single k (1:ℂ)∈Submodule.span ℂ (f '' Set.Iio j) := inside
    have flag : o.indices 147610=0 := by simpa [yes] using rr.flag
    refine ⟨_,_,b,c,run,hcost,?_,frm⟩
    refine ⟨pm,rfl,?_,co,cur.scalars,rr.source_columns,?_,skip F f j k cur.good inside⟩
    · simp [reset,rr.counter,flag,j]
    · intro i hi;exact (rr.previous i hi).trans (cov i hi).symm
  · have no : EuclideanSpace.single k (1:ℂ)∉Submodule.span ℂ (f '' Set.Iio j) := inside
    have flag : o.indices 147610=1 := by simpa [no] using rr.flag
    obtain ⟨sp,ncol,_,_⟩:=rr.accepted no
    let d:=updatedScale c j (computedScale o)
    refine ⟨_,_,b+1,d,run,hcost,?_,frm⟩
    refine ⟨pm,rfl,?_,co,updatedScale_ne_zero c j _ cur.scalars sp,rr.source_columns,?_,accept F f j k cur.good inside⟩
    · simp [reset,rr.counter,flag,j]
    · intro i hi
      by_cases old : i.val<b
      · have ep:=updatedScale_previous (candidate f j k) c j i (computedScale o) (show i<j from old)
        exact (rr.previous i old).trans ((cov i old).symm.trans ep.symm)
      · have eq : i=j := Fin.ext (show i.val=b by omega)
        subst i;exact ncol

end NLARootAssemblyCoordinateDriver
end
