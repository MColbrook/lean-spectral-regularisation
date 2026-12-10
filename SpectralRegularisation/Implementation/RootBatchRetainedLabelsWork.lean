module

public import SpectralRegularisation.Implementation.RootBatchPhysicalRatioWork
public import SpectralRegularisation.Implementation.RootLocalStagePotentialDataWork

@[expose] public section

/-! Any unflagged label with a four-factor score estimate has true
ratio at most 16M. For a corrected basis the manuscript's 1.1 column,
dual-row and inverse-gap bounds give strictly less than 24M.
The labels on which the comparisons are made stay fixed. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch
open DeterministicSpectralRegularisation NLASpectralBounds NLAResolventTrueVectors NLARootLocalStagePotential
open scoped Matrix.Norms.L2Operator

theorem unflagged_bound {M K estimate : ℝ} (accuracy : K/4≤estimate) (unflagged : ¬4*M<estimate) :
    K≤16*M := by linarith only [accuracy,le_of_not_gt unflagged]

theorem corrected_ratio_bound {x y invGap x' y' invGap' M : ℝ}
    (threshold : 0<M) (hx : 0≤x) (hy : 0≤y) (hg : 0≤ invGap)
    (hx' : 0≤x') (hy' : 0≤y') (hg' : 0≤ invGap')
    (left : x'≤(11/10)*x) (right : y'≤(11/10)*y) (gap : invGap'≤(11/10)*invGap)
    (before : x*y*invGap≤16*M) : x'*y'*invGap'<24*M := by
  have prod:=mul_le_mul left right hy' (by positivity)
  have joined:=mul_le_mul prod gap hg' (by positivity)
  calc
    _ ≤ ((11/10)*x)*((11/10)*y)*((11/10)*invGap):=joined
    _ = (1331/1000)*(x*y*invGap):=by ring
    _ ≤ (1331/1000)*(16*M):=mul_le_mul_of_nonneg_left before (by norm_num)
    _ < _:=by linarith only [threshold]

theorem retained_card_and_quality {r s m : ℕ} (p : Parameters) (D : SourceData p.n r s)
    (score : Fin p.n→ℝ) (flags : Finset (Fin p.n)) (count : flags.card≤m)
    (observed : ∀ i,i∈flags ↔ 4*M p < score i) (accuracy : ∀ i,trueRatio D i/4≤score i)
    (x y g x' y' g' : Fin p.n→ℝ)
    (values : ∀ i,trueRatio D i=x i*y i*g i)
    (positive : ∀ i,0≤x i ∧ 0≤y i ∧ 0≤g i ∧ 0≤x' i ∧ 0≤y' i ∧ 0≤g' i)
    (post : ∀ i,i∉flags → x' i≤(11/10)*x i ∧ y' i≤(11/10)*y i ∧ g' i≤(11/10)*g i) :
    p.n-m≤flagsᶜ.card ∧ ∀ i∈flagsᶜ,trueRatio D i≤16*M p ∧ x' i*y' i*g' i<24*M p ∧ x' i*y' i*g' i<Q p := by
  classical
  have npos : (0:ℝ)<p.n:=by exact_mod_cast (show 0<p.n by have:=p.order;omega)
  have rp:=p.radius_positive
  have mpos : 0<M p:=by unfold M;positivity
  constructor
  · rw [Finset.card_compl,Fintype.card_fin];omega
  · intro i mem
    have nf : i∉flags:=Finset.mem_compl.mp mem
    have bound:=unflagged_bound (accuracy i) (fun h=>nf ((observed i).2 h))
    obtain ⟨lx,ly,lg⟩:=post i nf
    obtain ⟨a,b,c,a',b',c'⟩:=positive i
    have adopted:=corrected_ratio_bound mpos a b c a' b' c' lx ly lg (by rwa [←values i])
    refine ⟨bound,adopted,?_⟩
    unfold Q;linarith only [adopted,mpos]

end NLARootBatch
end
