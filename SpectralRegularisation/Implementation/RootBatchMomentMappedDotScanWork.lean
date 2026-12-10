module

public import SpectralRegularisation.Implementation.RootBatchMomentDotMemoryWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentSpatialPricedScanWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLAPolynomialDegree NLARootBatch.Packed
open scoped BigOperators
def mappedDotHeaders : List ℕ := [185350,185351,185352,185353,185354,185355,185356,185357,185358]
def mappedDotFeatureAt (a : MachineState) (i : ℕ) :=
  a.indices 185352+2*(i*a.indices 185353+a.indices 185354)
def mappedDotScan := Scan.code 185359 185351 mappedDotStep
structure MappedDotPrefix (a : MachineState) (u v : ℕ→ℂ) (j : ℕ) (s : MachineState) : Prop where
  headers : ∀ k,k∈mappedDotHeaders → s.indices k=a.indices k
  old : ∀ x,x<a.indices 185357 → s.memory x=a.memory x
  left : ∀ i,i<j → NLAPolynomialDegree.readComplex s.memory (a.indices 185357) i=star (u i)
  right : ∀ i,i<j → NLAPolynomialDegree.readComplex s.memory (a.indices 185358) i=v i
  high : ∀ k,186000≤k → s.indices k=a.indices k ∧ s.registers k=a.registers k
  front : s.indices 31=a.indices 31

/-- A full paid support gather, including both indirections, with exact
conjugate and product vectors. No coarse-neighborhood scan is hidden here. -/
theorem gather_mapped_dot (a : MachineState) (n : ℕ) (u v : ℕ→ℂ) (labels positions : ℕ→ℕ)
    (zero : a.indices 185359=0) (count : a.indices 185351=n)
    (apart : a.indices 185357+2*n≤a.indices 185358)
    (live : a.indices 185358+2*n≤a.indices 31)
    (labelSpan : ∀ i,i<n → a.indices 185350+i<a.indices 185357)
    (mapSpan : ∀ i,i<n → a.indices 185355+labels i<a.indices 185357)
    (featureSpan : ∀ i,i<n → mappedDotFeatureAt a i+2≤a.indices 185357)
    (productSpan : ∀ i,i<n → a.indices 185356+2*positions i+2≤a.indices 185357)
    (labelWords : ∀ i,i<n → a.memory (a.indices 185350+i)=(labels i:ℝ))
    (mapWords : ∀ i,i<n → a.memory (a.indices 185355+labels i)=(positions i:ℝ))
    (featureWords : ∀ i,i<n → NLAPolynomialDegree.readComplex a.memory (mappedDotFeatureAt a i) 0=u i)
    (productWords : ∀ i,i<n → NLAPolynomialDegree.readComplex a.memory (a.indices 185356+2*positions i) 0=v i) :
    ∃ t f,execute mappedDotScan t {a with pc:=0}=some f ∧ Halted mappedDotScan f ∧
      t≤(∑ i∈Finset.range n,(65+11*Nat.clog 2 (labels i+1)+11*Nat.clog 2 (positions i+1)))+1 ∧
      (∀ i,i<n → NLAPolynomialDegree.readComplex f.memory (a.indices 185357) i=star (u i)) ∧
      (∀ i,i<n → NLAPolynomialDegree.readComplex f.memory (a.indices 185358) i=v i) ∧
      (∀ x,x<a.indices 185357 → f.memory x=a.memory x) ∧
      (∀ k,186000≤k → f.indices k=a.indices k ∧ f.registers k=a.registers k) ∧
      f.indices 31=a.indices 31 := by
  let fee := fun i=>63+11*Nat.clog 2 (labels i+1)+11*Nat.clog 2 (positions i+1)
  have step : ∀ j s,j<n → MappedDotPrefix a u v j s →
      s.indices 185359=j → s.indices 185351=n →
      ∃ t f,execute mappedDotStep t {s with pc:=0}=some f ∧ Halted mappedDotStep f ∧ t≤fee j ∧
        MappedDotPrefix a u v (j+1) f ∧ f.indices 185359=j+1 ∧ f.indices 185351=n := by
    intro j s hj inv rank limit
    have sh (k : ℕ) (member : k∈mappedDotHeaders) := inv.headers k member
    have labelRead : s.memory (s.indices 185350+s.indices 185359)=(labels j:ℝ) := by
      rw [sh 185350 (by decide),rank,inv.old _ (labelSpan j hj)];exact labelWords j hj
    have mapRead : s.memory (s.indices 185355+labels j)=(positions j:ℝ) := by
      rw [sh 185355 (by decide),inv.old _ (mapSpan j hj)];exact mapWords j hj
    obtain ⟨t,f,run,halt,cost,advance,left,right,mem,ix,re,front⟩ :=
      mapped_dot_step {s with pc:=0} rfl (labels j) (positions j) labelRead mapRead
        (by simp only [sh 185357 (by decide),sh 185358 (by decide)];omega)
    have L : mappedDotLeftAddress {s with pc:=0}=a.indices 185357+2*j := by
      simp only [mappedDotLeftAddress,sh 185357 (by decide),rank]
    have R : mappedDotRightAddress {s with pc:=0}=a.indices 185358+2*j := by
      simp only [mappedDotRightAddress,sh 185358 (by decide),rank]
    have U : mappedDotFeatureAddress {s with pc:=0}=mappedDotFeatureAt a j := by
      simp only [mappedDotFeatureAddress,mappedDotFeatureAt,sh 185352 (by decide),
        sh 185353 (by decide),sh 185354 (by decide),rank]
    have frame : ∀ x,x≠a.indices 185357+2*j → x≠a.indices 185357+2*j+1 →
        x≠a.indices 185358+2*j → x≠a.indices 185358+2*j+1 → f.memory x=s.memory x := by
      simpa only [L,R] using mem
    have newL : NLAPolynomialDegree.readComplex f.memory (a.indices 185357+2*j) 0=star (u j) := by
      calc
        _ = star (NLAPolynomialDegree.readComplex s.memory (mappedDotFeatureAt a j) 0) := by simpa only [L,U] using left
        _ = _ := congrArg star ((complex_read_prefix a.memory s.memory _ _ inv.old (featureSpan j hj)).trans (featureWords j hj))
    have newR : NLAPolynomialDegree.readComplex f.memory (a.indices 185358+2*j) 0=v j := by
      have value : NLAPolynomialDegree.readComplex f.memory (a.indices 185358+2*j) 0=
          NLAPolynomialDegree.readComplex s.memory (a.indices 185356+2*positions j) 0 := by
        simpa only [R,sh 185356 (by decide)] using right
      exact value.trans ((complex_read_prefix a.memory s.memory _ _ inv.old (productSpan j hj)).trans (productWords j hj))
    refine ⟨t,f,run,halt,cost,?_,by simpa only [rank] using advance,?_⟩
    · constructor
      · intro k member
        have bounds : 185350≤k ∧ k<185359 := by
          simp only [mappedDotHeaders,List.mem_cons,List.not_mem_nil,or_false] at member;omega
        exact (ix k bounds.1 (by omega) (by omega) (Or.inl (by omega))).trans (inv.headers k member)
      · intro x hx
        exact (frame x (by omega) (by omega) (by omega) (by omega)).trans (inv.old x hx)
      · intro i hi
        by_cases sameIndex : i=j
        · subst i;simpa only [NLAPolynomialDegree.readComplex,Nat.mul_zero,Nat.add_zero,Nat.add_assoc] using newL
        · have ij : i<j := by omega
          have same := complex_read_off_pair s.memory f.memory (a.indices 185357+2*j)
            (a.indices 185358+2*j) (a.indices 185357+2*i) frame
            (Or.inl (by omega)) (Or.inl (by omega))
          have word : NLAPolynomialDegree.readComplex f.memory (a.indices 185357) i=NLAPolynomialDegree.readComplex s.memory (a.indices 185357) i := by
            simpa only [NLAPolynomialDegree.readComplex,Nat.mul_zero,Nat.add_zero,Nat.add_assoc] using same
          exact word.trans (inv.left i ij)
      · intro i hi
        by_cases sameIndex : i=j
        · subst i;simpa only [NLAPolynomialDegree.readComplex,Nat.mul_zero,Nat.add_zero,Nat.add_assoc] using newR
        · have ij : i<j := by omega
          have same := complex_read_off_pair s.memory f.memory (a.indices 185357+2*j)
            (a.indices 185358+2*j) (a.indices 185358+2*i) frame
            (Or.inr (by omega)) (Or.inl (by omega))
          have word : NLAPolynomialDegree.readComplex f.memory (a.indices 185358) i=NLAPolynomialDegree.readComplex s.memory (a.indices 185358) i := by
            simpa only [NLAPolynomialDegree.readComplex,Nat.mul_zero,Nat.add_zero,Nat.add_assoc] using same
          exact word.trans (inv.right i ij)
      · intro k hk
        exact ⟨(ix k (by omega) (by omega) (by omega) (Or.inr (by omega))).trans (inv.high k hk).1,
          (re k (by omega)).trans (inv.high k hk).2⟩
      · exact front.trans inv.front
    · exact (ix 185351 (by decide) (by decide) (by decide) (Or.inl (by decide))).trans limit
  have start : MappedDotPrefix a u v 0 a := by
    exact ⟨fun _ _=>rfl,fun _ _=>rfl,by intro i hi;omega,by intro i hi;omega,fun _ _=>⟨rfl,rfl⟩,rfl⟩
  obtain ⟨t,f,run,halt,clock,done,_,_⟩ :=
    scan_by_local_price 185359 185351 n mappedDotStep (MappedDotPrefix a u v) fee step a start zero count
  refine ⟨t,{f with pc:=Scan.finish mappedDotStep},run,halt,?_,done.left,done.right,done.old,done.high,done.front⟩
  simpa only [fee,show ∀ i,63+11*Nat.clog 2 (labels i+1)+11*Nat.clog 2 (positions i+1)+2=
    65+11*Nat.clog 2 (labels i+1)+11*Nat.clog 2 (positions i+1) from fun i=>by omega] using clock
#print axioms gather_mapped_dot
end NLARootBatch.MomentConstruction
end
