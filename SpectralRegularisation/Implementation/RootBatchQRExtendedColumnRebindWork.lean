module

public import SpectralRegularisation.Implementation.RootBatchQRRebindResidentWork
public import SpectralRegularisation.Implementation.RootBatchQRDenseWordPlanesWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
namespace NLARootBatch.Packed
open Matrix DeterministicSpectralRegularisation

theorem qr_component_eq_of_groupEntry {lhs rhs : Bool→ℕ→ℕ→ℝ} {i j : ℕ} (p : Bool)
    (eq : groupEntry lhs i j=groupEntry rhs i j) : lhs p i j=rhs p i j:=by
  cases p
  · exact congrArg Complex.re eq
  · exact congrArg Complex.im eq

theorem qr_rebind_extended_column {N j b : ℕ} {a : MachineState} {Q : Matrix (Fin N) (Fin j) ℂ}
    {A : Matrix (Fin N) (Fin (j+1)) ℂ} {old : Bool→Bool→ℕ→ℕ→ℝ}
    (bank : ∀ adj,QRTableSource a adj N j b (old adj))
    (oldp : ∀ i k,groupEntry (old false) i.val k.val=Q i k) (olda : ∀ i k,groupEntry (old true) i.val k.val=Qᴴ i k)
    (kept : ∀ i (k : Fin j),A i k.castSucc=Q i k)
    (newp : ∀ i k,groupEntry (qrDensePlanes a N false) i.val k.val=A i k)
    (newa : ∀ i k,groupEntry (qrDensePlanes a N true) i.val k.val=Aᴴ i k) :
    ∀ adj,QRTableSource a adj N j b (qrDensePlanes a N adj):=by
  intro adj;apply (bank adj).rebind
  intro p i hi k hk;apply qr_component_eq_of_groupEntry p
  cases adj
  · have prior:=oldp ⟨i,hi⟩ ⟨k,hk⟩
    have next:=newp ⟨i,hi⟩ (Fin.castSucc ⟨k,hk⟩)
    exact prior.trans ((kept _ _).symm.trans next.symm)
  · have prior:=olda ⟨i,hi⟩ ⟨k,hk⟩
    have next:=newa (Fin.castSucc ⟨i,hi⟩) ⟨k,hk⟩
    change groupEntry (old true) i k=star (Q ⟨k,hk⟩ ⟨i,hi⟩) at prior
    change groupEntry (qrDensePlanes a N true) i k=star (A ⟨k,hk⟩ (Fin.castSucc ⟨i,hi⟩)) at next
    rw [kept] at next
    exact prior.trans next.symm
end NLARootBatch.Packed
end
