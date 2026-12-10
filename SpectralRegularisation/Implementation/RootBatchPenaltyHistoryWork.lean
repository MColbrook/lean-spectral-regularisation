module

public import SpectralRegularisation.Implementation.RootBatchAcceptedRecordErrorWork
public import SpectralRegularisation.Implementation.RootLocalStagePotentialAlgebraWork

@[expose] public section

/-! Frobenius coefficient of the retained real sign records. Each
correction requires two real dot products and the conjugate of the
stored scalar, with the same sign convention as the phase search. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Log
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential

def rdot {n : ℕ} (a b : Fin n→ℝ) : ℝ := ∑ i,a i*b i
def pairTerm {n : ℕ} (r : Term n) (u v : Fin n→ℝ) : ℂ :=
  star r.t*((rdot r.u0 u:ℝ):ℂ)*((rdot v r.v0:ℝ):ℂ)
def realDirection {n : ℕ} (u v : Fin n→ℝ) : CMatrix n := rowOuter (fun i=>(u i:ℂ)) (fun j=>(v j:ℂ))

theorem record_pairing {n : ℕ} (r : Term n) (u v : Fin n→ℝ) :
    Matrix.trace ((nominal r)ᴴ*realDirection u v)=pairTerm r u v := by
  rw [trace_cross]
  simp only [pairTerm,rdot,Complex.ofReal_sum,Complex.ofReal_mul,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  simp [nominal,realDirection,rowOuter]
  ring

theorem pending_pairings {n : ℕ} (E : CMatrix n) (base k : ℕ) (mem : ℕ→ℝ) (u v : Fin n→ℝ) :
    Matrix.trace ((proxyMatrix E base k mem)ᴴ*realDirection u v)=
      Matrix.trace (Eᴴ*realDirection u v)+∑ j∈Finset.range k,pairTerm (storedTerm n (recordBase n base j) mem) u v := by
  induction k with
  | zero => simp [proxyMatrix]
  | succ k ih =>
    rw [proxyMatrix,Finset.sum_range_succ,←add_assoc,←proxyMatrix,Matrix.conjTranspose_add,
      Matrix.add_mul,Matrix.trace_add,ih,record_pairing,Finset.sum_range_succ,add_assoc]

theorem proxy_coefficient (p : Parameters) (E : CMatrix p.n) (base k : ℕ) (mem : ℕ→ℝ) (u v : Fin p.n→ℝ) :
    coefficient p (proxyMatrix E base k mem) (realDirection u v)=
      coefficient p E (realDirection u v)+((2*nu p*p.radius:ℝ):ℂ)*
        ∑ j∈Finset.range k,pairTerm (storedTerm p.n (recordBase p.n base j) mem) u v := by
  rw [coefficient,pending_pairings,mul_add];rfl

theorem exact_pending_error (p : Parameters) (E : CMatrix p.n) (base k : ℕ) (mem : ℕ→ℝ)
    (u v : Fin p.n→ℝ) (c : ℂ) :
    ‖(c+((2*nu p*p.radius:ℝ):ℂ)*∑ j∈Finset.range k,pairTerm (storedTerm p.n (recordBase p.n base j) mem) u v)-
      coefficient p (proxyMatrix E base k mem) (realDirection u v)‖=‖c-coefficient p E (realDirection u v)‖ := by
  rw [proxy_coefficient,add_sub_add_right_eq_sub]

end NLARootBatch.Log
end
