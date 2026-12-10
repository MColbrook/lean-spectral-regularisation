module

public import SpectralRegularisation.Implementation.RootDepthTwoRadiusWork
public import SpectralRegularisation.Implementation.RootPhaseParametersExecutionWork
public import SpectralRegularisation.Implementation.RootLiteralFirstSelectionThresholdWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootDepthOne
open DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootTerminalContinuation
  NLARootPaperDyadicRadius NLABalancedRecoveryStageSequence NLARootPhaseParametersProgram

def threshold1 (p : Parameters) : ℝ :=
  p.delta^2*(paperM p.n 1:ℝ)/((2:ℝ)^40*(p.n:ℝ)^2*(p.L:ℝ))

structure RadiusAt (p : Parameters) (r : ℝ) : Prop where
  positive : 0<r
  dyadic : ∃ j : ℤ,r=(2:ℝ)^j
  feasible : r^2≤threshold1 p
  next : threshold1 p<(2*r)^2

def retarget (p : Parameters) (r : ℝ) (a : RadiusAt p r) : Parameters :=
  {p with
    depth:=1
    radius:=r
    radius_positive:=a.positive
    radius_dyadic:=a.dyadic
    radius_feasible:=a.feasible
    radius_next:=a.next}

def setup : Program := [.indexLiteral 107800 1 1,.indexLiteral 120090 0 2,.indexLiteral 120092 2 3,.halt]
def setState (s : MachineState) : MachineState :=
  {s with pc:=3,indices:=Function.update (Function.update (Function.update s.indices 107800 1) 120090 0) 120092 2}
def choose := sequenceProgram setup (sequenceProgram phaseProgram radiusProgram)

structure RadiusFrame (p : Parameters) (s f : MachineState) : Prop where
  memory : f.memory=s.memory
  port : ∀ j, j∈[0,31,91010,118000,120001,120002,120003,120004] → f.indices j=s.indices j
  delta : f.registers 90000=s.registers 90000
  depth : f.indices 107800=1
  m : f.indices 107700=paperM p.n 1
  zero : f.indices 120090=0
  two : f.indices 120092=2

theorem choose_correct (p : Parameters) (s : MachineState) (pc : s.pc=0) (n : s.indices 0=p.n)
    (level : s.indices 91010=p.L) (delta : s.registers 90000=p.delta) (large : 2^20≤p.n) :
    ∃ ticks f, execute choose ticks s=some f ∧ Halted choose f ∧ ticks≤10000*(p.n+1)+200*(p.L+1)+5 ∧
      RadiusAt p (f.registers 106180) ∧ RadiusFrame p s f := by
  let u:={setState s with pc:=0}
  have start : execute setup 3 s=some (setState s):=by simp [setup,setState,execute,step,pc]
  have hs : Halted setup (setState s):=rfl
  have un : u.indices 0=p.n:=by simpa [u,setState] using n
  have ul : u.indices 91010=p.L:=by simpa [u,setState] using level
  have depth : u.indices 107800=1:=by simp [u,setState]
  have zero : u.indices 120090=0:=by simp [u,setState]
  have two : u.indices 120092=2:=by simp [u,setState]
  obtain ⟨k,v,ev,hv,ck,phase⟩:=NLARootPhaseParameters.phaseProgram_correct u rfl (un ▸ p.order)
  let a:={v with pc:=0}
  have an : a.indices 0=p.n:=phase.dimension.trans un
  have al : a.indices 91010=p.L:=(phase.indices 91010 (by decide) (by decide) (Or.inl (by decide))).trans ul
  have ad : a.registers 90000=p.delta:=(congrFun phase.reals 90000).trans delta
  have am : a.indices 107700=paperM p.n 1:=by
    rw [show a.indices 107700=v.indices 107700 by rfl,phase.m_value,un,depth,paperM,if_neg (Nat.not_lt_of_ge large)]
  have positive : 0<a.registers 90000:=ad ▸ p.delta_positive
  have half : a.registers 90000<1/2:=ad ▸ p.delta_half
  have ord : 2≤a.indices 0:=an ▸ p.order
  have lv : 1≤a.indices 91010:=al ▸ p.level_positive
  have cover : 64*(a.indices 0:ℝ)/a.registers 90000≤(2:ℝ)^(a.indices 91010):=by rw [an,al,ad];exact p.level_cover
  have upper : a.indices 107700≤a.indices 0:=phase.m_upper.trans_eq phase.dimension.symm
  have cost:=radiusProgram_cover_clock a ord lv phase.m_positive upper positive half cover
  obtain ⟨f,ex,hh,_,vld⟩:=radiusProgram_correct a rfl ord lv phase.m_positive upper positive half
  have th : threshold a=threshold1 p:=by simp only [threshold,threshold1,ad,am,an,al]
  have preserve (j : ℕ) (i0 : j≠107701) (i1 : j≠107702) (i2 : j≠107700) (i3 : j≠107710)
      (bound : j<107801 ∨ 108000≤j) : f.indices j=u.indices j :=
    (vld.indices j i0 i1).trans (phase.indices j i2 i3 bound)
  have inner:=execute_sequence _ _ _ _ _ _ _ ev hv ex
  have hi:=halted_sequence phaseProgram radiusProgram _ hh
  rw [un] at ck
  rw [al] at cost
  refine ⟨3+1+(k+1+(4*halvingCount (threshold a)+16)),_,execute_sequence _ _ _ _ _ _ _ start hs inner,
    halted_sequence _ _ _ hi,by omega,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact ⟨vld.positive,⟨_,vld.radius_zpow⟩,th ▸ vld.feasible,th ▸ vld.next_failure⟩
  · exact vld.memory.trans phase.memory
  · intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    change f.indices j=s.indices j
    rw [preserve j (by omega) (by omega) (by omega) (by omega) (by omega)]
    simp [u,setState,Function.update_of_ne (show j≠107800 by omega),Function.update_of_ne (show j≠120090 by omega),Function.update_of_ne (show j≠120092 by omega)]
  · exact (vld.reals 90000 (Or.inl (by decide))).trans (congrFun phase.reals _)
  · exact (preserve _ (by decide) (by decide) (by decide) (by decide) (Or.inl (by decide))).trans depth
  · exact (vld.indices 107700 (by decide) (by decide)).trans am
  · exact (preserve _ (by decide) (by decide) (by decide) (by decide) (Or.inr (by decide))).trans zero
  · exact (preserve _ (by decide) (by decide) (by decide) (by decide) (Or.inr (by decide))).trans two

#print axioms choose_correct
end NLARootDepthOne
end
