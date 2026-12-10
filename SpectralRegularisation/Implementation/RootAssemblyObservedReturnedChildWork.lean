module

public import SpectralRegularisation.Implementation.RootAssemblyReusableChildExtractionWork
public import SpectralRegularisation.Implementation.RootAssemblyObservedRetainedCountWork
public import SpectralRegularisation.Implementation.RootAssemblyCurrentRetainedReferenceWork
public import SpectralRegularisation.Implementation.RootAssemblyCurrentChildSizeWork
public import SpectralRegularisation.Implementation.RootAssemblyCurrentMatrixViewWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootRecurrentSelector
  NLAIndividualReferenceSelector NLARootAssemblyRetainedLabels NLARootAssemblyRetainedCollection
  NLARootAssemblyStoredChild NLARootAssemblyFirstStop NLARootAssemblyPhysicalChild NLARootAssemblyRetainedInput
  NLAMatrixMemoryRefinement NLARootLiteralFirstSelection
open scoped Matrix.Norms.L2Operator
/-- The actual returned, corrected reference supplies every argument to the
ordinary child-extraction kernel, at either of the two accelerated depths. -/
theorem current_returned_child {p:Parameters} {A base:CMatrix p.n} {j:ℕ}
    {b r f:MachineState} (h:RoundObservation p A base j b r f)
    (accelerates:accelerated p) (stopped:f.indices 114016=0) (bad:0<f.indices 114013):
    let n:=p.n
    let δ:=p.delta
    let out:=destBase n (f.indices 120002) (f.indices 114011) (f.indices 31)+2*(n*n)
    ∃ (t : ℕ) (final : MachineState) (m : ℕ) (e : Fin m ↪ Fin n),
      execute core t {f with pc:=0}=some final ∧ Halted core final ∧ t≤2120*(n+1)^3 ∧
      final.indices 0=n ∧ final.indices 114013=f.indices 114013 ∧ final.registers 90000=f.registers 90000 ∧
      final.indices 91063=out+2*(n*n)+4*n ∧ final.indices 91064=out+4*(n*n)+4*n ∧
      final.indices 91065=out+8*(n*n)+4*n ∧ final.indices 31=out+10*(n*n)+4*n ∧
      n-m=f.indices 114013 ∧ 0<n-m ∧ n-m<n ∧ (p.depth=0 → (n-m)^1000≤n^947) ∧ (p.depth=1 → (n-m)^50≤n^39) ∧
      m+f.indices 114013=n ∧ StrictMono e ∧
      (∀ k : Fin n,(∃ i,e i=k) ↔ scoreWord f k≤(f.registers 114001)^2) ∧
      let B:=matrix n f 120001
      let X:=matrix n f 120002
      let W:=matrix n f 120003
      let S:=readMatrix final.memory (final.indices 91063) n
      let J:=readMatrix final.memory (final.indices 91064) n
      let T:=readMatrix final.memory (final.indices 91065) n
      let Y:=J*X
      let Z:=W*S
      let Hc:=T.submatrix (trailing n m) (trailing n m)
      T=J*B*S ∧ J*S=1 ∧ S*J=1 ∧ ‖S‖*‖J‖≤1.02 ∧ Y*Z=1 ∧ Z*Y=1 ∧
      T=Y*diagonal (nodes n f)*Z ∧ ‖Hc‖≤1.02*(1+δ/3) ∧ ‖(1/2:ℂ)•Hc‖≤1 ∧
      (∀ a b : Fin n,m ≤ a.val → b.val<m → T a b=0) ∧
      ∀ i : Fin m,let P:=basisProjector Y Z (e i)
        (∀ a : Fin n,m ≤ a.val → Y a (e i)=0) ∧ (∀ a b : Fin n,m ≤ a.val → P a b=0) ∧
          P*T=nodes n f (e i) • P ∧ ‖P‖≤1.02*f.registers 114001*NLASpectralBounds.nearestGap (nodes n f) (e i) :=by
  intro n δ out
  obtain ⟨dim,_,_,_,bound,_,_,_,_,cap⟩:=current_retained_reference h accelerates stopped
  obtain ⟨small,first,second⟩:=current_child_size accelerates bound
  obtain ⟨span,close,xw,wx,diag,X,W,V⟩:=current_assembly_matrix h
  have measured (i:Fin n) (keep:scoreWord f i≤(f.registers 114001)^2):
      ‖basisProjector (matrix n f 120002) (matrix n f 120003) i‖≤f.registers 114001*NLASpectralBounds.nearestGap (nodes n f) i:=by
    rw [X,W,V]
    exact cap i keep
  obtain ⟨t,last,m,e,ex,hx,time,ordNum,countReg,deltaReg,sp,jp,tp,endp,count,pos,lt,part,ordering,retained,math⟩:=
    child_from_current_reference dim span h.seed.input_bound p.delta_half close ⟨xw,wx⟩ diag bad small (current_retained_dimension h)
      (NLASpectralBounds.nearestGap (nodes n f)) measured
  exact ⟨t,last,m,e,ex,hx,time,ordNum,countReg,deltaReg,sp,jp,tp,endp,count,pos,lt,
    fun dep=>by rw [count];exact first dep,fun dep=>by rw [count];exact second dep,part,ordering,retained,math⟩
end NLARootIndividualReference
end
