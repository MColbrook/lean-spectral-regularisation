module

public import SpectralRegularisation.Implementation.RootAssemblyFrozenBatchLabelsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 18000
namespace NLARootAssemblyStoredChild
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootLiteralFirstSelection
  NLARootAssemblyFirstStop NLARootAssemblyRetainedCollection NLARootAssemblyRetainedLabels
  NLARootAssemblyPhysicalChild NLARootAssemblyFirstNonterminal NLAMatrixMemoryRefinement
open scoped Matrix.Norms.L2Operator Classical

/-- Use the physical frozen 4M estimates as the collector test and Q=32M as
the independent projector bound after correction. The real retained columns
are exactly the originally unflagged ones; the discarded dimension is the
actual number of flags. The resulting physical child is H/2. -/
theorem child_from_frozen_batch {p:Parameters} {A:CMatrix p.n} {δ:ℝ} (s:MachineState)
    (scores:Fin p.n→ℝ) (flags:Finset (Fin p.n)) (gap:Fin p.n→ℝ)
    (dim:s.indices 0=p.n) (span:s.indices 120001+2*(p.n*p.n)≤s.indices 31) (normA:‖A‖≤1) (half:δ<1/2)
    (close:‖matrix p.n s 120001-A‖<δ/3)
    (inv:matrix p.n s 120002*matrix p.n s 120003=1 ∧ matrix p.n s 120003*matrix p.n s 120002=1)
    (diag:matrix p.n s 120001=matrix p.n s 120002*diagonal (nodes p.n s)*matrix p.n s 120003)
    (nonneg:∀ i,0≤scores i) (marked:∀ i,i∈flags ↔ 4*M p<scores i) (threshold:s.registers 114001=4*M p)
    (words:∀ i:Fin p.n,scoreWord s i=(scores i)^2) (count:s.indices 114013=flags.card)
    (pos:0<flags.card) (lt:flags.card<p.n)
    (cap:∀ i:Fin p.n,i∉flags → ‖basisProjector (matrix p.n s 120002) (matrix p.n s 120003) i‖≤Q p*gap i):
    let out:=destBase p.n (s.indices 120002) (s.indices 114011) (s.indices 31)+2*(p.n*p.n)
    ∃ (t : ℕ) (final : MachineState) (m : ℕ) (e : Fin m ↪ Fin p.n),
      execute core t {s with pc:=0}=some final ∧ Halted core final ∧ t≤2120*(p.n+1)^3 ∧
      final.indices 0=p.n ∧ final.indices 114013=s.indices 114013 ∧ final.registers 90000=s.registers 90000 ∧
      final.indices 91063=out+2*(p.n*p.n)+4*p.n ∧ final.indices 91064=out+4*(p.n*p.n)+4*p.n ∧
      final.indices 91065=out+8*(p.n*p.n)+4*p.n ∧ final.indices 31=out+10*(p.n*p.n)+4*p.n ∧
      p.n-m=flags.card ∧ 0<p.n-m ∧ p.n-m<p.n  ∧
      m+flags.card=p.n ∧ StrictMono e ∧
      (∀ k : Fin p.n,(∃ i,e i=k) ↔ k∉flags) ∧
      let B:=matrix p.n s 120001
      let X:=matrix p.n s 120002
      let W:=matrix p.n s 120003
      let S:=readMatrix final.memory (final.indices 91063) p.n
      let J:=readMatrix final.memory (final.indices 91064) p.n
      let T:=readMatrix final.memory (final.indices 91065) p.n
      let Y:=J*X
      let Z:=W*S
      let Hc:=T.submatrix (trailing p.n m) (trailing p.n m)
      T=J*B*S ∧ J*S=1 ∧ S*J=1 ∧ ‖S‖*‖J‖≤1.02 ∧ Y*Z=1 ∧ Z*Y=1 ∧
      T=Y*diagonal (nodes p.n s)*Z ∧ ‖Hc‖≤1.02*(1+δ/3) ∧ ‖(1/2:ℂ)•Hc‖≤1 ∧
      (∀ a b : Fin p.n,m ≤ a.val → b.val<m → T a b=0) ∧
      ∀ i : Fin m,let P:=basisProjector Y Z (e i)
        (∀ a : Fin p.n,m ≤ a.val → Y a (e i)=0) ∧ (∀ a b : Fin p.n,m ≤ a.val → P a b=0) ∧
          P*T=nodes p.n s (e i) • P ∧ ‖P‖≤1.02*Q p*gap (e i) :=by
  intro out
  obtain ⟨test,counts⟩:=frozen_batch_labels s scores flags nonneg marked threshold words count
  have ratio:Q p=8*s.registers 114001:=by rw [threshold];unfold Q;ring
  have good (i:Fin p.n) (h:scoreWord s i≤(s.registers 114001)^2):
      ‖basisProjector (matrix p.n s 120002) (matrix p.n s 120003) i‖≤s.registers 114001*(8*gap i):=by
    calc _ ≤ Q p*gap i:=cap i ((test i).mp h)
         _ = _:=by rw [ratio];ring
  obtain ⟨t,f,m,e,run,halt,clock,dw,bad,dlt,sp,jp,tp,large,total,positive,less,sum,mono,chosen,T,js,sj,cond,yz,zy,
    diagonal,old,small,tri,columns⟩:=child_from_current_reference dim span normA half close inv diag
      (by rwa [count]) (by rwa [count]) counts (fun i=>8*gap i) good
  refine ⟨t,f,m,e,run,halt,clock,dw,bad,dlt,sp,jp,tp,large,total.trans count,positive,less,by rwa [←count],
    mono,fun i=>(chosen i).trans (test i),T,js,sj,cond,yz,zy,diagonal,old,small,tri,?_⟩
  intro i
  obtain ⟨a,b,c,d⟩:=columns i
  refine ⟨a,b,c,d.trans_eq ?_⟩
  rw [ratio]
  ring
end NLARootAssemblyStoredChild
end
