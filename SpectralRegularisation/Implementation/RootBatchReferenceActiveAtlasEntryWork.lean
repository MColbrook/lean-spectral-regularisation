module

public import SpectralRegularisation.Implementation.RootBatchReferenceAtlasGramOrientationWork
public import SpectralRegularisation.Implementation.RootBatchReferenceOriginalTaylorAndNearAtlasWork
public import SpectralRegularisation.Implementation.RootBatchReferenceUntouchedSingletonDiagonalWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentGeometry
open Matrix
open scoped BigOperators
inductive ActiveAtlasTerm (k r s T:ℕ) where
  | near (label:Fin k)
  | taylor (level:Fin (T+1))(first:Fin k)(term:Fin (r*s))
namespace ActiveAtlasTerm
def active {k r s T:ℕ}(x:Fin k→ℂ)(z:ℂ):ActiveAtlasTerm k r s T→Prop
  | .near j=>firstFar z (x j) T=none
  | .taylor h i _=>FirstCellRank x h.val i ∧ sortedRankCell x h.val i∈acceptedKeys x z T h.val
def vector {k r s T:ℕ}(x:Fin k→ℂ)(U:Fin k→Fin r→ℂ):ActiveAtlasTerm k r s T→Fin k→ℂ
  | .near j=>fun i=>if i=j then 1 else 0
  | .taylor h i b=>sourceTaylorFeature x U h.val i b
def height {k r s T:ℕ}:ActiveAtlasTerm k r s T→ℕ
  | .near _=>T+1
  | .taylor h _ _=>h.val
def slot {k r s T:ℕ} (W:ℕ):ActiveAtlasTerm k r s T→ℕ
  | .near j=>W+j.val
  | .taylor h i b=>(h.val*k+i.val)*(r*s)+b.val
def entry {k r s T:ℕ}(mem:ℕ→ℝ)(A D W:ℕ)(a b:ActiveAtlasTerm k r s T):ℂ:=
  if a.height<b.height then star (NLAPolynomialDegree.readComplex mem (A+2*(b.slot W*D+a.slot W)) 0)
  else NLAPolynomialDegree.readComplex mem (A+2*(a.slot W*D+b.slot W)) 0
end ActiveAtlasTerm
theorem active_atlas_entry {k r s τ:ℕ}(x:Fin k→ℂ)(U:Fin k→Fin r→ℂ)(z:ℂ)(G:Matrix (Fin k) (Fin k) ℂ)
    (hermitian:G.IsHermitian)(sep:∀i j:Fin k,i≠j → ((2:ℝ)^τ)⁻¹≤‖x i-x j‖)
    (mem:ℕ→ℝ)(A D W:ℕ)(err:ℝ)
    (tt:∀h (i:Fin k),FirstCellRank x h i → sortedRankCell x h i∈acceptedKeys x z (τ+14) h →
      ∀g,h≤g → ∀j:Fin k,FirstCellRank x g j → sortedRankCell x g j∈acceptedKeys x z (τ+14) g →
      ∀u v:Fin (r*s),‖NLAPolynomialDegree.readComplex mem (measuredPairAddress A D k (r*s) g j.val h i.val u.val v.val) 0-trueTaylorPair x U G g h j i u v‖≤err)
    (st:∀h (i:Fin k),FirstCellRank x h i → sortedRankCell x h i∈acceptedKeys x z (τ+14) h → ∀j:Fin k,
      firstFar z (x j) (τ+14)=none → ∀b:Fin (r*s),‖NLAPolynomialDegree.readComplex mem (trueNearAddress A D W k (r*s) h i.val b.val j.val) 0-trueNearValue x U G h i j b‖≤err)
    (ss:∀j:Fin k,‖NLAPolynomialDegree.readComplex mem (nearDiagonalAddress A D W j.val) 0-G j j‖≤err)
    (a b:ActiveAtlasTerm k r s (τ+14))(live:a.active x z)(live':b.active x z):
    ‖a.entry mem A D W b-gramVectorPair G (a.vector x U) (b.vector x U)‖≤err:=by
  have reverse (v:ℂ)(L R:Fin k→ℂ)(bound:‖v-gramVectorPair G L R‖≤err):‖star v-gramVectorPair G R L‖≤err:=by
    rw [←gram_vector_pair_swap G hermitian L R,←star_sub,norm_star]
    exact bound
  cases a with
  | near i =>
    cases b with
    | near j =>
      have same:i=j:=unresolved_unique x z sep live live'
      subst j
      simp only [ActiveAtlasTerm.entry,ActiveAtlasTerm.height,lt_self_iff_false,ite_false,ActiveAtlasTerm.vector,gram_vector_diagonal]
      exact ss i
    | taylor h j v =>
      have no:¬τ+14+1<h.val:=by omega
      simp only [ActiveAtlasTerm.entry,ActiveAtlasTerm.height,no,ite_false,ActiveAtlasTerm.vector,gram_vector_near]
      exact st h.val j live'.1 live'.2 i live v
  | taylor h i v =>
    cases b with
    | near j =>
      have yes:h.val<τ+14+1:=h.isLt
      simp only [ActiveAtlasTerm.entry,ActiveAtlasTerm.height,yes,ite_true]
      apply reverse
      change ‖_-gramVectorPair G (fun y=>if y=j then 1 else 0) (sourceTaylorFeature x U h.val i v)‖≤err
      rw [gram_vector_near];exact st h.val i live.1 live.2 j live' v
    | taylor g j u =>
      by_cases order:h.val<g.val
      · simp only [ActiveAtlasTerm.entry,ActiveAtlasTerm.height,order,ite_true]
        apply reverse
        exact tt h.val i live.1 live.2 g.val order.le j live'.1 live'.2 u v
      · simp only [ActiveAtlasTerm.entry,ActiveAtlasTerm.height,order,ite_false]
        exact tt g.val j live'.1 live'.2 h.val (le_of_not_gt order) i live.1 live.2 v u
end NLARootBatch.MomentGeometry
end
