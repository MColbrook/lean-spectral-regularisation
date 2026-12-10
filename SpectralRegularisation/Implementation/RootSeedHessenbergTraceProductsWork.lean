module

public import SpectralRegularisation.Implementation.RootSeedHessenbergOuterExecutionWork
public import SpectralRegularisation.Implementation.RootSeedMatrixProductsWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedHessenbergPair
open DeterministicSpectralRegularisation NLARootSeedSparsePair NLARootSeedPairCoefficients
open scoped Matrix.Norms.L2Operator

def traceLeft {n : ℕ} (pairs : List (CMatrix n × CMatrix n)) : CMatrix n := (pairs.map Prod.fst).prod

def traceRight {n : ℕ} (pairs : List (CMatrix n × CMatrix n)) : CMatrix n := (pairs.reverse.map Prod.snd).prod

theorem traceLeft_append {n : ℕ} (pairs : List (CMatrix n × CMatrix n)) (M N : CMatrix n) :
    traceLeft (pairs++[(M,N)])=traceLeft pairs*M := by
  simp [traceLeft,List.map_append,List.prod_append]

theorem traceRight_append {n : ℕ} (pairs : List (CMatrix n × CMatrix n)) (M N : CMatrix n) :
    traceRight (pairs++[(M,N)])=N*traceRight pairs := by
  simp [traceRight,List.reverse_append,List.map_append,List.prod_append]

theorem trace_products_inverse {n : ℕ} (pairs : List (CMatrix n × CMatrix n))
    (hPair : ∀e ∈ pairs, e.1*e.2=1 ∧ e.2*e.1=1) :
    traceLeft pairs*traceRight pairs=1 ∧ traceRight pairs*traceLeft pairs=1 := by
  simpa only [traceLeft,traceRight,NLARootSeedMatrixProducts.leftProduct,
    NLARootSeedMatrixProducts.rightProduct] using NLARootSeedMatrixProducts.pair_products_inverse pairs hPair

theorem trace_products_seed_bounds {n : ℕ} (hn : 1 ≤ n) (pairs : List (CMatrix n × CMatrix n))
    (hCount : pairs.length ≤ n*n) (eps : ℝ) (heps : eps ≤ NLARootSeedProductBudget.seedEpsilon n)
    (hQual : ∀e ∈ pairs, e.1*e.2=1 ∧ e.2*e.1=1 ∧ ‖e.1‖ ≤ 1 ∧ ‖e.2‖ ≤ 1+eps) :
    ‖traceLeft pairs‖ ≤ 1 ∧ ‖traceRight pairs‖ ≤ (100:ℝ)/99 := by
  have h:=NLARootSeedMatrixProducts.seed_products_bound n hn pairs hCount
    (fun e he => ⟨(hQual e he).1,(hQual e he).2.1⟩)
    (fun e he => (hQual e he).2.2.1)
    (fun e he => ((hQual e he).2.2.2).trans (add_le_add (le_refl (1:ℝ)) heps))
  simpa only [traceLeft,traceRight,NLARootSeedMatrixProducts.leftProduct,
    NLARootSeedMatrixProducts.rightProduct] using h.2.2

theorem pair_trace_products {n k : ℕ} {s f : MachineState} (ht : PairTrace n k s f) :
    ∃pairs : List (CMatrix n × CMatrix n), pairs.length=k ∧
      (∀e ∈ pairs, e.1*e.2=1 ∧ e.2*e.1=1 ∧ ‖e.1‖ ≤ 1 ∧ ‖e.2‖ ≤ 1+2*(1/2)^(s.indices 18)) ∧
      matrixWords f.memory (f.indices 15) n=traceLeft pairs*matrixWords s.memory (s.indices 15) n*traceRight pairs ∧
      matrixWords f.memory (f.indices 16) n=traceLeft pairs*matrixWords s.memory (s.indices 16) n ∧
      matrixWords f.memory (f.indices 17) n=matrixWords s.memory (s.indices 17) n*traceRight pairs := by
  induction k generalizing s f with
  | zero =>
    obtain ⟨rfl,hEnd⟩:=ht
    refine ⟨[],rfl,?_,?_,?_,?_⟩
    · simp
    · simp [traceLeft,traceRight]
    · simp [traceLeft]
    · simp [traceRight]
  | succ k ih =>
    obtain ⟨u,p,q,col,hr,hp,hq,hcol,hpq,hci,hcj,ho,hRest⟩:=ht
    let z : MachineState:={u with pc:=outerAfterBase}
    let v:=outerControlState z
    have hf:=outer_control_frame z
    have hBaseH : v.indices 15=s.indices 15 :=
      (hf.2.2 15 (by decide) (by decide) (by decide)).trans ho.hbase
    have hBaseU : v.indices 16=s.indices 16 :=
      (hf.2.2 16 (by decide) (by decide) (by decide)).trans ho.ubase
    have hBaseV : v.indices 17=s.indices 17 :=
      (hf.2.2 17 (by decide) (by decide) (by decide)).trans ho.vbase
    have hBits : v.indices 18=s.indices 18 :=
      (hf.2.2 18 (by decide) (by decide) (by decide)).trans ho.bits
    have hMem : v.memory=u.memory:=hf.1
    have hVH : matrixWords v.memory (v.indices 15) n=matrixWords u.memory (s.indices 15) n := by rw [hBaseH,hMem]
    have hVU : matrixWords v.memory (v.indices 16) n=matrixWords u.memory (s.indices 16) n := by rw [hBaseU,hMem]
    have hVV : matrixWords v.memory (v.indices 17) n=matrixWords u.memory (s.indices 17) n := by rw [hBaseV,hMem]
    obtain ⟨pairs,hLen,hQual,hH,hU,hV⟩:=ih (s:=v) hRest
    let M:=sparsePair p q (coefficients u.registers 80)
    let N:=sparsePair p q (coefficients u.registers 68)
    refine ⟨pairs++[(M,N)],by simp [hLen],?_,?_,?_,?_⟩
    · intro e he
      rcases List.mem_append.mp he with hold|hnew
      · simpa only [hBits] using hQual e hold
      · have heq : e=(M,N):=List.mem_singleton.mp hnew
        subst e
        exact ⟨ho.embedded_left_inverse,ho.embedded_right_inverse,ho.embedded_left_norm,ho.embedded_right_norm⟩
    · rw [traceLeft_append,traceRight_append,hH,hVH,ho.hmatrix]
      simp only [M,N,Matrix.mul_assoc]
    · rw [traceLeft_append,hU,hVU,ho.umatrix]
      simp only [M,N,Matrix.mul_assoc]
    · rw [traceRight_append,hV,hVV,ho.vmatrix]
      simp only [M,N,Matrix.mul_assoc]

end NLARootSeedHessenbergPair
end
