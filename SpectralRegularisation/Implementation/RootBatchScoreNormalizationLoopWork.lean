module

public import SpectralRegularisation.Implementation.RootBatchScoreNormalizationPointWork

@[expose] public section

/-! The normalization sweep visits the current candidate tables once,
writes one real coefficient per label and protects all earlier memory. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Normalize
open DeterministicSpectralRegularisation NLALocalIterationMixedMomentLoopCode

def loop : Program := code 130710 0 130711 point

def inputDen (a : MachineState) (j : ℕ) : ℝ :=
  let t:=a.indices 17+2*j
  a.memory t*a.memory t+a.memory (t+1)*a.memory (t+1)

def quotient (a : MachineState) (j : ℕ) := a.memory (a.indices 15+2*j)/inputDen a j

def kept (i : ℕ) : Prop := i<130710 ∨ 130725 ≤ i ∨ i=130712

structure Sweep (a : MachineState) (k : ℕ) (s : MachineState) : Prop where
  values : ∀ j,j<k→s.memory (a.indices 31+2*j)=quotient a j
  memory : ∀ x,x<a.indices 31 ∨ a.indices 31+2*a.indices 0≤x → s.memory x=a.memory x
  indices : ∀ i,kept i→s.indices i=a.indices i
  reals : ∀ i,7 ≤ i→s.registers i=a.registers i

theorem loop_correct (a : MachineState) (pc : a.pc=0) (zero : a.indices 130710=0)
    (one : a.indices 130711=1) (two : a.indices 130712=2)
    (xs : a.indices 15+2*a.indices 0≤a.indices 31) (ps : a.indices 17+2*a.indices 0≤a.indices 31)
    (nz : ∀ j,j<a.indices 0→inputDen a j≠0) :
    ∃ t b,execute loop t a=some b ∧ Halted loop b ∧ Sweep a (a.indices 0) b ∧ t≤15*a.indices 0+1 := by
  let N:=a.indices 0
  let inv:=Sweep a
  have body (j : ℕ) (s : MachineState) (hj : j<N) (_ : s.pc=0)
      (counter : s.indices 130710=j) (count : s.indices 0=N) (plus : s.indices 130711=1)
      (si : inv j s) :
      ∃ t b,execute loop t {s with pc:=1}=some b ∧ t≤13 ∧
        loop[b.pc]?=some (.indexAdd 130710 130710 130711 0) ∧
        b.indices 130710=j ∧ b.indices 0=N ∧ b.indices 130711=1 ∧
        inv (j+1) (countedLoopBump b 130710 130711 0) := by
    let start:={s with pc:=0}
    let done1:=doneState start
    let out:=relocateState 1 done1
    have two' : s.indices 130712=2:=(si.indices 130712 (Or.inr (Or.inr rfl))).trans two
    have off : offset start=2*j:=by change s.indices 130710*s.indices 130712=2*j;rw [counter,two',Nat.mul_comm]
    have ac : alpha start=a.indices 15+2*j:=by unfold alpha;rw [off];exact congrArg (fun d=>d+2*j) (si.indices 15 (Or.inl (by decide)))
    have pa : pair start=a.indices 17+2*j:=by unfold pair;rw [off];exact congrArg (fun d=>d+2*j) (si.indices 17 (Or.inl (by decide)))
    have ds : dst start=a.indices 31+2*j:=by unfold dst;rw [off];exact congrArg (fun d=>d+2*j) (si.indices 31 (Or.inl (by decide)))
    have ff : s.indices 31=a.indices 31:=si.indices 31 (Or.inl (by decide))
    have jn : j<a.indices 0:=hj
    have realPart : re start=a.memory (a.indices 17+2*j):=by unfold re;rw [pa];exact si.memory _ (Or.inl (by omega))
    have imagPart : im start=a.memory (a.indices 17+2*j+1):=by
      unfold im;rw [pa];change s.memory (a.indices 17+2*j+s.indices 130711)=_;rw [plus]
      exact si.memory _ (Or.inl (by omega))
    have dval : den start=inputDen a j:=by unfold den inputDen;rw [realPart,imagPart]
    have alphaVal : start.memory (alpha start)=a.memory (a.indices 15+2*j):=by
      rw [ac];exact si.memory _ (Or.inl (by omega))
    obtain ⟨ex,ht⟩:=point_execution start rfl (dval ▸ nz j jn)
    obtain ⟨ep,inc⟩:=kernel_execute 130710 0 130711 point {s with pc:=1} done1 rfl 13 ex ht
    have idx (i : ℕ) (hi : i<130720 ∨ 130725 ≤ i) : out.indices i=s.indices i:=point_indices start i hi
    have mem : out.memory=Function.update s.memory (a.indices 31+2*j) (quotient a j):=by
      change Function.update start.memory (dst start) (start.memory (alpha start)/den start)=_
      rw [ds,dval,alphaVal];rfl
    refine ⟨13,out,ep,le_rfl,inc,(idx _ (Or.inl (by decide))).trans counter,
      (idx _ (Or.inl (by decide))).trans count,(idx _ (Or.inl (by decide))).trans plus,?_⟩
    constructor
    · intro k hk
      change out.memory _=_
      rw [mem]
      by_cases h : k=j
      · subst k;exact Function.update_self _ _ _
      · rw [Function.update_of_ne (by omega)];exact si.values k (by omega)
    · intro x hx
      change out.memory x=_
      rw [mem,Function.update_of_ne (by omega)]
      exact si.memory _ hx
    · intro i hi
      have k : i≠130710:=by unfold kept at hi;omega
      change Function.update out.indices 130710 _ i=_
      rw [Function.update_of_ne k,idx _ (by unfold kept at hi;omega)]
      exact si.indices _ hi
    · intro i hi
      exact (point_reals start _ hi).trans (si.reals _ hi)
  have startInv : inv 0 a:=⟨by intro j hj;omega,fun _ _=>rfl,fun _ _=>rfl,fun _ _=>rfl⟩
  obtain ⟨t,b,ex,bpc,_,_,_,invB,tt⟩:=countedLoop_execution_at loop 130710 0 130711 0 1
    (point.length+1) N 13 (by decide) (by decide) (guard_at ..) inv body N 0 a (by omega) pc zero rfl one startInv
  exact ⟨t,b,ex,code_halted _ _ _ _ _ bpc,{invB with},by simpa only [N,Nat.mul_comm] using tt⟩

end NLARootBatch.Normalize
end
