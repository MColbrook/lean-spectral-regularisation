module

public import SpectralRegularisation.Implementation.RootBatchMomentSingletonRowStateWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLARootBatch.MomentGeometry
/-- Reuse Lean's checked Nodup.getElem_inj for the physical ordinal list. -/
theorem singleton_labels_injective {k : ℕ} (xs : List (Fin k)) (nodup : xs.Nodup) :
    Function.Injective (fun i : Fin xs.length=>xs[i.val].val) := by
  intro i j same
  apply Fin.ext
  exact nodup.getElem_inj.mp (Fin.ext same)
theorem advance_singleton_rows {k j : ℕ} {xs : List (Fin k)} {a s : MachineState}
    (inv : SingletonRowsPrefix xs a j s) (less : j<xs.length)
    (injective : Function.Injective (fun i : Fin xs.length=>xs[i.val].val))
    (positive : 0<a.indices 192101)
    (words : StoredOrdinals xs (a.indices 190480) a.memory)
    (listRoom : a.indices 190480+xs.length≤a.indices 192100)
    (productRoom : coarseMomentProductBase a+2*xs.length≤a.indices 192100) :
    ∃ t f,execute singletonMomentRowStep t {s with pc:=0}=some f ∧ Halted singletonMomentRowStep f ∧
      t≤56+11*Nat.clog 2 (k+1) ∧ SingletonRowsPrefix xs a (j+1) f := by
  let s0:={s with pc:=0}
  have now : SingletonRowsPrefix xs a j s0:=⟨inv.count,inv.indices,inv.registers,inv.done,inv.unchanged⟩
  have sourceWords : StoredOrdinals xs (s0.indices 190480) s0.memory := by
    rw [now.indices 190480 (by decide +kernel)]
    intro i hi
    rw [now.frozen _ (by omega)]
    exact words i hi
  obtain ⟨t,f,ex,hf,cost,count,data,mem,ix,re⟩:=singleton_moment_row_step xs s0 rfl sourceWords
    (by rw [now.count];exact less)
  let addr:=singletonLabelMomentAddress a xs[j].val
  have frame (x : ℕ) (h0 : x≠addr) (h1 : x≠addr+1) : f.memory x=s0.memory x := by
    exact mem x (by simpa only [now.address,now.count,addr] using h0)
      (by simpa only [now.address,now.count,addr] using h1)
  have source : singletonMomentSource s0=coarseMomentProductBase a+2*j := by
    simp only [singletonMomentSource,now.product,now.count]
  have readOriginal : NLAPolynomialDegree.readComplex s0.memory (coarseMomentProductBase a+2*j) 0=
      NLAPolynomialDegree.readComplex a.memory (coarseMomentProductBase a) j := by
    have r0:=now.frozen (coarseMomentProductBase a+2*j) (by omega)
    have r1:=now.frozen (coarseMomentProductBase a+2*j+1) (by omega)
    simp only [Nat.add_assoc] at r1
    simp only [NLAPolynomialDegree.readComplex,Nat.mul_zero,Nat.add_zero,Nat.add_assoc,r0,r1]
  have stored : NLAPolynomialDegree.readComplex f.memory addr 0=
      (a.registers 192520:ℂ)*NLAPolynomialDegree.readComplex a.memory (coarseMomentProductBase a) j := by
    rw [source,readOriginal,now.registers 192520 (by decide +kernel)] at data
    simpa only [now.address,now.count,addr] using data
  refine ⟨t,f,ex,hf,cost,?_⟩
  constructor
  · exact count.trans (congrArg (fun z=>z+1) now.count)
  · intro z outside;exact (ix z outside).trans (now.indices z outside)
  · intro z outside;exact (re z outside).trans (now.registers z outside)
  · intro i used
    by_cases current : i.val=j
    · simpa only [current,addr] using stored
    · have old:i.val<j:=by omega
      have neq : xs[i.val].val≠xs[j].val := by
        intro same
        have equal:=injective (a₁:=i) (a₂:=⟨j,less⟩) same
        exact current (congrArg Fin.val equal)
      have apart : singletonLabelMomentAddress a xs[i.val].val+2≤addr ∨
          addr+2≤singletonLabelMomentAddress a xs[i.val].val := by
        rcases lt_or_gt_of_ne neq with lower|upper
        · exact Or.inl (singleton_label_addresses_separated a _ _ positive lower)
        · exact Or.inr (singleton_label_addresses_separated a _ _ positive upper)
      have r0:=frame (singletonLabelMomentAddress a xs[i.val].val)
        (by rcases apart with h|h <;>omega) (by rcases apart with h|h <;>omega)
      have r1:=frame (singletonLabelMomentAddress a xs[i.val].val+1)
        (by rcases apart with h|h <;>omega) (by rcases apart with h|h <;>omega)
      have same : NLAPolynomialDegree.readComplex f.memory (singletonLabelMomentAddress a xs[i.val].val) 0=
          NLAPolynomialDegree.readComplex s0.memory (singletonLabelMomentAddress a xs[i.val].val) 0 := by
        simp only [NLAPolynomialDegree.readComplex,Nat.mul_zero,Nat.add_zero,r0,r1]
      exact same.trans (now.done i old)
  · intro x away
    have next:=away (⟨j,less⟩:Fin xs.length) (by simp)
    exact (frame x next.1 next.2).trans (now.unchanged x (fun i hi=>away i (by omega)))
#print axioms singleton_labels_injective
#print axioms advance_singleton_rows
end NLARootBatch.MomentConstruction
end
