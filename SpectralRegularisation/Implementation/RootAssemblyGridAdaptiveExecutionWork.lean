module


public import SpectralRegularisation.Implementation.RootAssemblyGridExecutedWork
public import SpectralRegularisation.Implementation.RootAssemblyGridGeometricWork
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyGridSelect
open DeterministicSpectralRegularisation NLARootAssemblyAdaptiveGrid NLARootAssemblyGridScan
open scoped BigOperators

/-- The order on the pair of indices is the usual row-major order:
the child index varies fastest. -/
def addressEquiv {p ell N : ℕ} (size : N=p*ell) : Fin p × Fin ell ≃ Fin N :=
  finProdFinEquiv.trans (finCongr size.symm)

theorem grid_clock {p ell n : ℕ} (hn : p+ell=n) :
    2*((2*(256*n)+1)*(19*(p*ell)+12))+20 ≤ 19500*(n+1)^3 := by
  have prod : p*ell ≤ n*n:=Nat.mul_le_mul (by omega) (by omega)
  calc _ ≤ 2*((2*(256*n)+1)*(19*(n*n)+12))+20 := by gcongr
       _ ≤ _ := by nlinarith [Nat.zero_le n,Nat.zero_le (n*n),Nat.zero_le (n*n*n)]

/-- The execution obtains the manuscript's adaptive shift for rectangles
encoded in ordinary machine memory. Inputs x, y, and radius are real
numbers at index positions corresponding to retained-child pairs. -/
theorem adaptive_run {p ell n : ℕ} (hn : p+ell=n) (he : 0<ell)
    (s : MachineState) (Nword : s.indices 11=p*ell) (qword : s.indices 17=256*n)
    (v : Fin p→ℂ) (μ : Fin ell→ℂ) (σ τ : Fin p→ℝ) (t δ : ℝ)
    (hδ : 0<δ) (hσ : ∀ i,0≤σ i) (hτ : ∀ i,σ i≤τ i ∧ τ i≤2*σ i)
    (ht : Real.sqrt ell≤t) (ht' : t≤2*Real.sqrt ell) (mass : (∑ i,σ i^2)≤64)
    (x y R : ℕ→ℝ) (table : Records s.memory (s.indices 16) (s.indices 11) x y R)
    (cx : ∀ i j,x (addressEquiv Nword (i,j))=((v i).re-(μ j).re)/(δ/(1048576*n)))
    (cy : ∀ i j,y (addressEquiv Nword (i,j))=((v i).im-(μ j).im)/(δ/(1048576*n)))
    (rad : ∀ i j,R (addressEquiv Nword (i,j))=max 1 (2*n*τ i/t)) :
    ∃ steps f,execute gridProgram steps {s with pc:=0}=some f ∧ Halted gridProgram f ∧
      steps ≤ 19500*(n+1)^3 ∧ f.memory=s.memory ∧
      (∀ j,22≤j → f.indices j=s.indices j ∧ f.registers j=s.registers j) ∧
      ∃ a b : ℤ, f.registers 8=(a:ℝ) ∧ f.registers 13=(b:ℝ) ∧
        |a|≤(256:ℤ)*n ∧ |b|≤(256:ℤ)*n ∧
        let γ:=δ/(1048576*n)
        let z : ℂ:=⟨γ*a,γ*b⟩
        ‖z‖<δ/1024 ∧ ∀ i j,δ/1048576*max (1/(n:ℝ)) (σ i/Real.sqrt ell)≤‖v i-(μ j+z)‖ := by
  let e:=addressEquiv Nword
  have pos (j : Fin (s.indices 11)) : 1≤R j := by
    obtain ⟨⟨i,k⟩,rfl⟩:=e.surjective j
    rw [show R (e (i,k))=max 1 (2*n*τ i/t) from rad i k];exact le_max_left _ _
  have bound : (∑ i : Fin (s.indices 11),25*(R i)^2)<(2*(s.indices 17:ℝ)+1)^2 := by
    rw [qword]
    calc _ = ∑ ij : Fin p × Fin ell,25*(R (e ij))^2 := (e.sum_comp (fun j=>25*(R j)^2)).symm
         _ = 25*(ell:ℝ)*∑ i,(max 1 (2*n*τ i/t))^2 := by
           rw [Fintype.sum_prod_type]
           simp only [e,rad,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
           simp_rw [←mul_assoc,←Finset.mul_sum]
           ring
         _ < _ := scaled_radius_budget hn he σ τ t hσ hτ ht mass
  obtain ⟨steps,f,ex,h,ct,mem,regs,a,ha,b,hb,va,vb,avoid⟩:=grid_run s x y R table pos bound
  have hab (c : ℤ) (hc : c∈side (s.indices 17)) : |c|≤(256:ℤ)*n := by
    simp only [side,qword,Finset.mem_Icc,Nat.cast_mul,Nat.cast_ofNat] at hc
    exact abs_le.mpr hc
  refine ⟨steps,f,ex,h,?_,mem,regs,a,b,va,vb,hab a ha,hab b hb,?_⟩
  · rw [qword,Nword] at ct;exact ct.trans (grid_clock hn)
  · apply selected_shift hn he v μ σ τ t δ hδ hσ hτ ht ht' a b (hab a ha) (hab b hb)
    intro i j
    simpa only [cx,cy,rad] using avoid (addressEquiv Nword (i,j))

end NLARootAssemblyGridSelect
end
