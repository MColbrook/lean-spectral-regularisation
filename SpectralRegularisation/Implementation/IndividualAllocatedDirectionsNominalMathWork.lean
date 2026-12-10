module

public import SpectralRegularisation.Implementation.IndividualAllocatedDirectionsPackWork
public import SpectralRegularisation.Implementation.IndividualCoordinateSuccessWork

@[expose] public section

/-! Exact links between copied physical real words and the logical
dyadic sign witness. These are memory meanings, not selection oracles. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualAllocatedDirectionsExecution
open DeterministicSpectralRegularisation NLAIndividualMatrixVector NLAIndividualCoordinateAdjustment

theorem logical_reals_before (n B base cut : ℕ) (logical original current : ℕ→ℝ)
    (hSpan : B+base+n ≤ cut)
    (hRel : ∀ address,original (B+address)=logical address)
    (hMemory : ∀ address,address < cut → current address=original address) :
    ∀ i : Fin n,current (B+base+i.val)=logical (base+i.val) := by
  intro i
  calc
    _=original (B+base+i.val) := hMemory _ (by have hi:=i.isLt;omega)
    _=logical (base+i.val) := by simpa only [Nat.add_assoc] using hRel (base+i.val)

theorem packed_logical (n B base output : ℕ) (logical before after : ℕ→ℝ)
    (hPack : readVector n after output=(fun i=>(before (B+base+i.val):ℂ)))
    (hValues : ∀ i : Fin n,before (B+base+i.val)=logical (base+i.val)) :
    readVector n after output=(fun i=>storedOutputDirection n logical base i) := by
  funext i
  change readVector n after output i=(logical (base+i.val):ℂ)
  rw [congrFun hPack i,hValues i]

theorem euclidean_logical (n base : ℕ) (v : Fin n → ℂ) (logical : ℕ→ℝ)
    (h : v=(fun i=>storedOutputDirection n logical base i)) :
    euclidean v=storedOutputDirection n logical base := by
  ext i
  change v i=(logical (base+i.val):ℂ)
  exact congrFun h i

end NLAIndividualAllocatedDirectionsExecution
end
