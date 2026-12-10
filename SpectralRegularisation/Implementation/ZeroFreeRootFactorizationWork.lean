module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Data.Multiset.Fintype
public import Mathlib.Tactic

@[expose] public section

/-! AI actual zero-free finite root factorization, including multiplicity.
The enumeration is an existential mathematical witness, not a RAM input oracle. -/
noncomputable section
namespace NLAZeroFreeRootFactorization
open scoped BigOperators
open Polynomial

theorem exists_normalized_root_factorization (F : Polynomial ℂ) (hF : F≠0)
    (hF0 : F.coeff 0≠0) :
    ∃ b : Fin F.natDegree → ℂ,
      (∀ i, F.IsRoot (b i) ∧ b i≠0) ∧
      F=Polynomial.C (F.coeff 0)*∏ i, (1-Polynomial.C ((b i)⁻¹)*Polynomial.X) := by
  classical
  have hcard : Fintype.card F.roots=F.natDegree := by
    rw [Multiset.card_coe,IsAlgClosed.card_roots_eq_natDegree]
  let e : Fin F.natDegree ≃ F.roots := (Fintype.equivFinOfCardEq hcard).symm
  let b : Fin F.natDegree → ℂ := fun i => (e i : ℂ)
  have hbroot : ∀ i, F.IsRoot (b i) := by
    intro i
    exact (Polynomial.mem_roots hF).mp (Multiset.coe_mem (x:=e i))
  have hbzero : ∀ i, b i≠0 := by
    intro i hi
    have h := hbroot i
    rw [hi,Polynomial.IsRoot,← Polynomial.coeff_zero_eq_eval_zero] at h
    exact hF0 h
  have hprod : (F.roots.map (fun z => Polynomial.X-Polynomial.C z)).prod=
      ∏ z : F.roots, (Polynomial.X-Polynomial.C (z:ℂ)) := by
    rw [← Multiset.map_univ F.roots (fun z : ℂ => Polynomial.X-Polynomial.C z)]
    rfl
  have henum : (∏ z : F.roots, (Polynomial.X-Polynomial.C (z:ℂ)))=
      ∏ i, (Polynomial.X-Polynomial.C (b i)) := by
    exact (Fintype.prod_equiv e (fun i => Polynomial.X-Polynomial.C (b i))
      (fun z => Polynomial.X-Polynomial.C (z:ℂ)) (fun i => rfl)).symm
  have hfactor : F=Polynomial.C F.leadingCoeff*∏ i, (Polynomial.X-Polynomial.C (b i)) := by
    have h := (Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
      (p:=F) (IsAlgClosed.card_roots_eq_natDegree (p:=F))).symm
    rwa [hprod,henum] at h
  have hlinear : ∀ i, Polynomial.X-Polynomial.C (b i)=
      Polynomial.C (-(b i))*(1-Polynomial.C ((b i)⁻¹)*Polynomial.X) := by
    intro i
    have hc : Polynomial.C (-(b i))*Polynomial.C ((b i)⁻¹)=(-1:Polynomial ℂ) := by
      rw [← map_mul]
      simp [hbzero i]
    symm
    calc
      Polynomial.C (-(b i))*(1-Polynomial.C ((b i)⁻¹)*Polynomial.X)
          =Polynomial.C (-(b i))-(Polynomial.C (-(b i))*Polynomial.C ((b i)⁻¹))*Polynomial.X := by ring
      _ = Polynomial.X-Polynomial.C (b i) := by rw [hc]; simp [sub_eq_add_neg,add_comm]
  simp_rw [hlinear] at hfactor
  rw [Finset.prod_mul_distrib,← map_prod,← mul_assoc,← map_mul] at hfactor
  have hconstant : F.coeff 0=F.leadingCoeff*∏ i, -(b i) := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    have h := congrArg (fun p : Polynomial ℂ => p.eval 0) hfactor
    simpa [Polynomial.eval_prod] using h
  refine ⟨b,fun i => ⟨hbroot i,hbzero i⟩,?_⟩
  rw [hconstant]
  exact hfactor

end NLAZeroFreeRootFactorization
end
