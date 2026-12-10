module

public import SpectralRegularisation.Implementation.RootAssemblyQRDenseCellFrameWork
public import SpectralRegularisation.Implementation.RootAssemblyQRLivePassDataWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootMixedQR
open Matrix DeterministicSpectralRegularisation

theorem advance_dense_factors {n k:ℕ} (next:k<n) {s f:MachineState}
    {A:Matrix (Fin n) (Fin k) ℂ} {R:Matrix (Fin k) (Fin k) ℂ}
    {B:Matrix (Fin n) (Fin (k+1)) ℂ} {T:Matrix (Fin (k+1)) (Fin (k+1)) ℂ}
    (old:DenseFactors A R s) (cop:CopiedFactors n k s f) (upper:T.IsUpperTriangular)
    (qw:storedColumn s (s.indices 107) (WithLp.toLp 2 (fun i=>B i (Fin.last k))))
    (rwds:storedColumn s (s.indices 109) (WithLp.toLp 2 (fun i=>T i (Fin.last k))))
    (beforeQ:∀ i:Fin n,∀ l:Fin k,B i l.castSucc=A i l) (beforeR:∀ i l:Fin k,T i.castSucc l.castSucc=R i l):
    DenseFactors B T f:=by
  have qp:=cop.high 178110 (by decide)
  have rp:=cop.high 178111 (by decide)
  refine ⟨next,by rw [qp,rp];exact old.separate,by rw [rp,cop.frontier];exact old.live,?_,?_,?_⟩
  · intro i j
    refine Fin.lastCases ?_ (fun l=>?_) j
    · change bankEntry f 178110 n k i.val=B i (Fin.last k)
      rw [q_cell_write cop i.isLt]
      exact Complex.ext (qw i).1 (qw i).2
    · change bankEntry f 178110 n l.val i.val=B i l.castSucc
      exact (q_cell_frame cop (l.isLt.trans next) i.isLt (Nat.ne_of_lt l.isLt) old.separate).trans ((old.columns i l).trans (beforeQ i l).symm)
  · intro i j
    refine Fin.lastCases ?_ (fun l=>?_) j
    · change bankEntry f 178111 n k i.val=T i (Fin.last k)
      rw [r_cell_write cop i.isLt]
      exact Complex.ext (rwds i).1 (rwds i).2
    · change bankEntry f 178111 n l.val i.val=T i l.castSucc
      rw [r_cell_frame cop next (lt_of_lt_of_le i.isLt next) (Or.inl (Nat.ne_of_lt l.isLt)) old.separate]
      refine Fin.lastCases ?_ (fun p=>?_) i
      · let row:Fin n:=⟨k,next⟩
        let col:Fin n:=⟨l.val,l.isLt.trans next⟩
        have hz:=old.lower row col (show col<row from l.isLt)
        have tz:T (Fin.last k) l.castSucc=0:=by apply upper;exact l.isLt
        exact hz.trans tz.symm
      · exact (old.triangular p l).trans (beforeR p l).symm
  · intro i j lower
    apply Eq.trans (r_cell_frame cop next i.isLt ?_ old.separate) (old.lower i j lower)
    by_cases eq:j.val=k
    · exact Or.inr ((by have lt : j.val < i.val := lower; omega))
    · exact Or.inl eq
end NLARootMixedQR
end
