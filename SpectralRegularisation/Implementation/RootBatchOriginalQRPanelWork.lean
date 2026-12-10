module

public import SpectralRegularisation.Implementation.RootBatchProduceSelectedRowWork
public import SpectralRegularisation.Implementation.RootBatchRepresentedMixedColumnsWork
public import SpectralRegularisation.Implementation.RootBatchTriangularNormWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1850000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANodewiseQuotient

def triangularCoordinates (a : MachineState) (left : Bool) (N count : ℕ) (gs : ℕ→SelectedGroup)
    (q : ℕ→ℕ→ℕ) : EuclideanSpace ℂ (Fin N):= WithLp.toLp 2 (fun i : Fin N=>targetReference a left gs q count i.val)

/-- Accumulate the true partitioned triangular coefficients and apply Q.
The final direction is copied to the selected slot of a persistent panel.
Column reconstruction and the lower norm bound of the mixed QR are the
only QR accuracy inputs. -/
theorem produce_original_qr_row (a : MachineState) (pc : a.pc=0) (N count b : ℕ) (N2 : 2≤N) (le : count≤N)
    (left : Bool) (gs : ℕ→SelectedGroup) (q : ℕ→ℕ→ℕ) (book : FrozenTargetGroups a N count left gs q)
    (zero : a.indices 133000=0) (num : a.indices 133002=count) (one : a.indices 133003=1)
    (qb : ℕ→ℕ) (basis : Bool→ℕ→ℕ→ℝ)
    (record : a.indices 133001+21*count+21≤a.indices 132797)
    (natural : ∀ x∈groupNaturalFields,a.memory (a.indices 133001+21*count+x.1)=(qb x.1:ℝ))
    (table : PendingThin (storedScene (groupAt a count) qb) N b N N basis)
    (cols : ∀ p,(storedScene (groupAt a count) qb).indices (columnPort p)+N≤a.indices 132797)
    (bias : ∀ p,(storedScene (groupAt a count) qb).indices (biasPort p)+N≤a.indices 132797)
    (precision : Fin N→ℕ) (coordinates : Fin N→ℂ) (original : Fin N→EuclideanSpace ℂ (Fin N))
    (R : Matrix (Fin N) (Fin N) ℂ) (part : GroupPartition a left N count gs q R coordinates)
    (initial : ∀ i<N,complexWord a.memory (a.indices 132797+2*i)=0)
    (budget : ∀ i,(2*N)^4≤2^(precision i)) (bound : ∀ i,‖coordinates i‖≤2*groupScale (precision i))
    (columns : ∀ i,‖mixedQRColumn basis R i-original i‖≤1/(groupScale (precision i))^8)
    (normed : ‖∑ i,coordinates i • original i‖≤2)
    (well : (3/4:ℝ)*‖triangularCoordinates a left N count gs q‖≤‖representedTarget a left N count gs q basis‖)
    (dim : a.indices 133012=N) (panel : directionSlot a left+2*N≤a.indices 132797) :
    ∃ t f,execute (produceSelectedRow left) t a=some f ∧ Halted (produceSelectedRow left) f ∧
      t≤groupClockPrefix gs q (a.indices 143000) count+(groupNaturalFields.map (fieldClock qb)).sum+basisProductCost N b+12*N+84 ∧
      ‖storedSelectedRow f (directionSlot a left) N-(∑ i,coordinates i • original i)‖≤1/(10000*(N:ℝ)^4) ∧
      ‖storedSelectedRow f (directionSlot a left) N-(∑ i,coordinates i • original i)‖<((N:ℝ)^3)⁻¹ ∧
      (∀ x,x<a.indices 132797 → (x<directionSlot a left ∨ directionSlot a left+2*N≤x) → f.memory x=a.memory x) ∧
      (∀ k,133017≤k → f.indices k=a.indices k) ∧ f.indices 31=a.indices 133011+4*(N+N)+2*N :=by
  have identify:=part.represented basis initial
  have err:=reconstruction_from_column_errors N2 precision original (mixedQRColumn basis R) coordinates budget bound columns
  rw [←identify] at err
  have nl : (1:ℝ)≤N:=by exact_mod_cast (show 1≤N by omega)
  have pw : (1:ℝ)≤(N:ℝ)^4:=one_le_pow₀ nl
  have sm : 1/(20000*(N:ℝ)^4)≤(1/8:ℝ):=by apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr;linarith
  have ub:=triangular_coordinate_norm (triangularCoordinates a left N count gs q)
    (representedTarget a left N count gs q basis) (∑ i,coordinates i • original i) well normed (err.trans sm)
  have amp (i : ℕ) (hi : i<N) : ‖targetReference a left gs q count i‖≤3:=
    (PiLp.norm_apply_le (triangularCoordinates a left N count gs q) (⟨i,hi⟩ : Fin N)).trans ub
  exact produce_selected_row a pc N count b N2 le left gs q book zero num one qb basis record natural table cols bias amp
    precision coordinates original (mixedQRColumn basis R) budget bound columns identify dim panel
end NLARootBatch.Packed
end
