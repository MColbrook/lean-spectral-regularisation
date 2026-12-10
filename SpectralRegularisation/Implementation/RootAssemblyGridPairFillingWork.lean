module


public import SpectralRegularisation.Implementation.RootAssemblyGridScoreFidelityWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyGridBuild
open DeterministicSpectralRegularisation NLARootAssemblyGridSelect

structure Filling (m m' : ℕ→ℝ) (base k : ℕ) (x y R : ℕ→ℝ) : Prop where
  table : Records m' base k x y R
  frame : ∀ j,j<base ∨ base+5*k≤j → m' j=m j

theorem filling_empty (m : ℕ→ℝ) (base : ℕ) (x y R : ℕ→ℝ) : Filling m m base 0 x y R := by
  refine ⟨?_,fun _ _=>rfl⟩
  exact ⟨by omega,by omega,by omega,by omega,by omega⟩

theorem filling_succ {m m' out : ℕ→ℝ} {base k : ℕ} {x y R : ℕ→ℝ}
    (h : Filling m m' base k x y R)
    (loX : out (base+5*k)=x k-R k) (hiX : out (base+5*k+1)=x k+R k)
    (loY : out (base+5*k+2)=y k-R k) (hiY : out (base+5*k+3)=y k+R k)
    (wt : out (base+5*k+4)=5*R k)
    (frame : ∀ j,j<base+5*k ∨ base+5*k+5≤j → out j=m' j) : Filling m out base (k+1) x y R := by
  have keep (j d : ℕ) (hj : j<k) (hd : d≤4) : out (base+5*j+d)=m' (base+5*j+d) := frame _ (Or.inl (by omega))
  constructor
  · constructor
    · intro j hj;by_cases eq : j=k
      · simpa only [eq] using loX
      · exact (keep j 0 (by omega) (by decide)).trans (h.table.lx j (by omega))
    · intro j hj;by_cases eq : j=k
      · simpa only [eq] using hiX
      · exact (keep j 1 (by omega) (by decide)).trans (h.table.ux j (by omega))
    · intro j hj;by_cases eq : j=k
      · simpa only [eq] using loY
      · exact (keep j 2 (by omega) (by decide)).trans (h.table.ly j (by omega))
    · intro j hj;by_cases eq : j=k
      · simpa only [eq] using hiY
      · exact (keep j 3 (by omega) (by decide)).trans (h.table.uy j (by omega))
    · intro j hj;by_cases eq : j=k
      · simpa only [eq] using wt
      · exact (keep j 4 (by omega) (by decide)).trans (h.table.wt j (by omega))
  · intro j hj;exact (frame j (by omega)).trans (h.frame j (by omega))

theorem coordinates {ell i j k : ℕ} (hj : j<ell) (eq : i*ell+j=k) :
    k/ell=i ∧ k%ell=j := by
  have rev : k=j+ell*i:=by rw [←eq];ac_rfl
  rw [rev,Nat.add_mul_div_left _ _ (by omega : 0<ell),Nat.div_eq_of_lt hj,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hj,zero_add]
  exact ⟨rfl,rfl⟩

end NLARootAssemblyGridBuild
end
