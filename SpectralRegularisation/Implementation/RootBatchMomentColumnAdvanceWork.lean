module

public import SpectralRegularisation.Implementation.RootBatchMomentColumnPrefixWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation
open scoped BigOperators
theorem advance_moment_column {a s : MachineState} {n q j : ℕ}
    {U : ℕ→ℕ→ℂ} {X : ℕ→ℂ} {labels positions : ℕ→ℕ}
    (inv : MomentColumnPrefix a n U X j s)
    (positive : 0<a.indices 192101) (less : j<q)
    (rows : (a.indices 190345*a.indices 192407+a.indices 190436)*a.indices 192408+q≤a.indices 192101)
    (column : coarseMomentFeatureId a<a.indices 192101)
    (arena : a.indices 192100+2*(a.indices 192101)^2≤a.indices 31)
    (inputs : PairMomentOperands (momentColumnState a j) n (U j) X labels positions)
    (safe : PairMomentSourceSafe (momentColumnState a j) n labels positions) :
    ∃ t f,execute pairColumnStep t {s with pc:=0}=some f ∧ Halted pairColumnStep f ∧
      t≤(∑ i∈Finset.range n,(65+11*Nat.clog 2 (labels i+1)+11*Nat.clog 2 (positions i+1)))+18*n+109 ∧
      MomentColumnPrefix a n U X (j+1) f ∧
      (∀ x,x<s.indices 31 → x≠momentColumnAddress a j → x≠momentColumnAddress a j+1 →
        f.memory x=s.memory x) := by
  have ds := inv.operands inputs safe
  have d : PairMomentOperands {s with pc:=0} n (U j) X labels positions :=
    ⟨ds.count,ds.labelSpan,ds.mapSpan,ds.featureSpan,ds.productSpan,
      ds.labelWords,ds.mapWords,ds.featureWords,ds.productWords⟩
  obtain ⟨t,f,ex,hf,fee,front,count,data,mem,ix,re⟩ :=
    pair_column_step {s with pc:=0} rfl n (U j) X labels positions d
  have address : pairMomentAddress {s with pc:=0}=momentColumnAddress a j := by
    change pairMomentAddress s=momentColumnAddress a j
    exact inv.address
  change f.indices 31=s.indices 31+4*n+2 at front
  change f.indices 192406=s.indices 192406+1 at count
  have grown : a.indices 31≤s.indices 31 := by rw [inv.front];omega
  have frame (x : ℕ) (hx : x<s.indices 31) (h0 : x≠momentColumnAddress a j)
      (h1 : x≠momentColumnAddress a j+1) : f.memory x=s.memory x := by
    exact mem x hx (by simpa only [address] using h0) (by simpa only [address] using h1)
  have region:=moment_column_address_in_arena a q j less rows column
  refine ⟨t,f,ex,hf,fee,?_,frame⟩
  constructor
  · exact count.trans (congrArg (fun z=>z+1) inv.count)
  · rw [front,inv.front,Nat.add_mul,Nat.one_mul]
    omega
  · intro k outside h0 h1
    exact (ix k outside h0 h1).trans (inv.indices k outside h0 h1)
  · intro k outside
    exact (re k outside).trans (inv.registers k outside)
  · intro x hx readSafe
    have away : x≠momentColumnAddress a j ∧ x≠momentColumnAddress a j+1 := by
      rcases readSafe with lower|upper <;>constructor <;>omega
    exact (frame x (lt_of_lt_of_le hx grown) away.1 away.2).trans (inv.original x hx readSafe)
  · intro i hi
    by_cases current : i=j
    · subst i
      simpa only [address] using data
    · have old : i<j := by omega
      have live:=moment_column_address_live a q i (by omega) rows column arena
      have separated:=moment_column_address_separated a i j positive old
      have r0:=frame (momentColumnAddress a i) (by omega) (by omega) (by omega)
      have r1:=frame (momentColumnAddress a i+1) (by omega) (by omega) (by omega)
      have same : NLAPolynomialDegree.readComplex f.memory (momentColumnAddress a i) 0=
          NLAPolynomialDegree.readComplex s.memory (momentColumnAddress a i) 0 := by
        simp only [NLAPolynomialDegree.readComplex,Nat.mul_zero,Nat.add_zero,r0,r1]
      exact same.trans (inv.done i old)
#print axioms advance_moment_column
end NLARootBatch.MomentConstruction
end
