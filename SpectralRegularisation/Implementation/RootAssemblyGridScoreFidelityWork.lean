module


public import SpectralRegularisation.Implementation.RootAssemblyGridTallyWork
public import SpectralRegularisation.Implementation.RootAssemblyGridRowBudgetWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyGridSelect
open DeterministicSpectralRegularisation NLARootAssemblyGridTest NLARootAssemblyGridScan
open scoped BigOperators Classical

structure Records (mem : ℕ→ℝ) (base N : ℕ) (x y R : ℕ→ℝ) : Prop where
  lx : ∀ i,i<N → mem (base+5*i)=x i-R i
  ux : ∀ i,i<N → mem (base+5*i+1)=x i+R i
  ly : ∀ i,i<N → mem (base+5*i+2)=y i-R i
  uy : ∀ i,i<N → mem (base+5*i+3)=y i+R i
  wt : ∀ i,i<N → mem (base+5*i+4)=5*R i

theorem computed_sum (col : Bool) (mem : ℕ→ℝ) (base N : ℕ) (x y R : ℕ→ℝ)
    (a b : ℝ) (table : Records mem base N x y R) :
    scorePrefix col mem base a b N =
      ∑ i : Fin N,if |a-x i|≤R i ∧ (col=false ∨ |b-y i|≤R i) then 5*R i else 0 := by
  classical
  induction N with
  | zero => simp [scorePrefix]
  | succ N ih =>
    have sub : Records mem base N x y R := by
      exact ⟨fun i h=>table.lx i (by omega),fun i h=>table.ux i (by omega),
        fun i h=>table.ly i (by omega),fun i h=>table.uy i (by omega),fun i h=>table.wt i (by omega)⟩
    rw [scorePrefix,Fin.sum_univ_castSucc,ih sub]
    congr 1
    have eqv (a c r : ℝ) : (c-r≤a ∧ a≤c+r) ↔ |a-c|≤r := by rw [abs_le];constructor <;> rintro ⟨h,j⟩ <;> constructor <;> linarith
    simp only [deltaScore,table.lx N (by omega),table.ux N (by omega),table.ly N (by omega),
      table.uy N (by omega),table.wt N (by omega),Fin.val_last]
    simp only [←eqv a (x N) (R N),←eqv b (y N) (R N),and_assoc]

theorem row_read (mem : ℕ→ℝ) (base N : ℕ) (x y R : ℕ→ℝ) (a : ℤ) (b : ℝ)
    (table : Records mem base N x y R) :
    scorePrefix false mem base a b N = rowScore (fun i : Fin N=>x i) (fun i=>R i) a := by
  simpa [rowScore] using computed_sum false mem base N x y R a b table

theorem column_read (mem : ℕ→ℝ) (base N : ℕ) (x y R : ℕ→ℝ) (a b : ℤ)
    (table : Records mem base N x y R) (pos : ∀ i : Fin N,1≤R i) :
    scorePrefix true mem base a b N<1 ↔ ∀ i : Fin N,R i<max (|(a:ℝ)-x i|) (|(b:ℝ)-y i|) := by
  rw [computed_sum true mem base N x y R a b table]
  simp only [Bool.true_eq_false,false_or]
  let term (i : Fin N) := if |(a:ℝ)-x i|≤R i ∧ |(b:ℝ)-y i|≤R i then 5*R i else 0
  change (∑ i,term i)<1 ↔ _
  constructor
  · intro h i
    by_contra! hi
    have nonneg (j : Fin N) : 0≤term j := by unfold term;split <;> linarith [pos j]
    have atMost : term i ≤ ∑ j,term j:=Finset.single_le_sum (fun j _=>nonneg j) (Finset.mem_univ i)
    simp only [term,if_pos (max_le_iff.mp hi)] at atMost
    linarith [pos i]
  · intro h
    have z (i : Fin N) : term i=0:=by
      apply if_neg
      intro hi
      exact (not_le_of_gt (h i)) (max_le hi.1 hi.2)
    simp [z]

end NLARootAssemblyGridSelect
end
