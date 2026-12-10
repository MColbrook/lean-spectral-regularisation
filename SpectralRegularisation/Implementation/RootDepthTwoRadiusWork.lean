module

public import SpectralRegularisation.Implementation.RootTerminalZeroSeedInstallWork
public import SpectralRegularisation.Implementation.RootPaperDyadicRadiusExecutionWork
public import SpectralRegularisation.Implementation.RootPaperDyadicRadiusRuntimeWork

@[expose] public section

/-! Specialize the ordinary-input seed to recursion depth two. The physical selector
m is set to one, and the published dyadic-radius program recomputes the largest
feasible radius. The five compacted arrays are preserved. -/
noncomputable section
set_option autoImplicit false
namespace NLARootDepthTwo
open DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootTerminalContinuation
  NLARootPaperDyadicRadius NLABalancedRecoveryStageSequence

def threshold2 (p : Parameters) : ℝ :=
  p.delta^2/((2:ℝ)^40*(p.n:ℝ)^2*(p.L:ℝ))

structure RadiusAt (p : Parameters) (r : ℝ) : Prop where
  positive : 0<r
  dyadic : ∃ j : ℤ,r=(2:ℝ)^j
  feasible : r^2≤threshold2 p
  next : threshold2 p<(2*r)^2

theorem m_two (n : ℕ) : paperM n 2=1 := by simp [paperM,NLARootPhaseParameters.phaseM]

def terminal (p : Parameters) (r : ℝ) (a : RadiusAt p r) : Parameters :=
  {p with
    depth:=2
    radius:=r
    radius_positive:=a.positive
    radius_dyadic:=a.dyadic
    radius_feasible:=by simpa [threshold2,m_two] using a.feasible
    radius_next:=by simpa [threshold2,m_two] using a.next}

def setup : Program := [.indexLiteral 107800 2 1,.indexLiteral 107700 1 2,.indexLiteral 114004 1 3,.halt]
def setState (s : MachineState) : MachineState :=
  {s with pc:=3,indices:=Function.update (Function.update (Function.update s.indices 107800 2) 107700 1) 114004 1}
def choose := sequenceProgram setup radiusProgram

structure RadiusFrame (s f : MachineState) : Prop where
  memory : f.memory=s.memory
  indices : ∀ j, j≠107800 → j≠107700 → j≠114004 → j≠107701 → j≠107702 → f.indices j=s.indices j
  delta : f.registers 90000=s.registers 90000
  depth : f.indices 107800=2
  m : f.indices 107700=1
  saved_m : f.indices 114004=1

theorem choose_correct (p : Parameters) (s : MachineState) (pc : s.pc=0) (n : s.indices 0=p.n)
    (level : s.indices 91010=p.L) (delta : s.registers 90000=p.delta) :
    ∃ ticks f, execute choose ticks s=some f ∧ Halted choose f ∧ ticks≤200*(p.L+1)+4 ∧
      RadiusAt p (f.registers 106180) ∧ RadiusFrame s f := by
  let u:={setState s with pc:=0}
  have start : execute setup 3 s=some (setState s) := by simp [setup,setState,execute,step,pc]
  have halt : Halted setup (setState s):=rfl
  have un : u.indices 0=p.n := by simpa [u,setState] using n
  have ul : u.indices 91010=p.L := by simpa [u,setState] using level
  have ud : u.registers 90000=p.delta:=delta
  have um : u.indices 107700=1:=by simp [u,setState]
  have nn : 2≤u.indices 0:=un ▸ p.order
  have ll : 1≤u.indices 91010:=ul ▸ p.level_positive
  have mm : 1≤u.indices 107700:=um.ge
  have mn : u.indices 107700≤u.indices 0:=by omega
  have dp : 0<u.registers 90000:=ud ▸ p.delta_positive
  have dh : u.registers 90000<1/2:=ud ▸ p.delta_half
  have uv : 64*(u.indices 0:ℝ)/u.registers 90000≤(2:ℝ)^(u.indices 91010):=by rw [un,ud,ul];exact p.level_cover
  have cap:=radiusProgram_cover_clock u nn ll mm mn dp dh uv
  obtain ⟨f,run,done,_,valid⟩:=radiusProgram_correct u rfl nn ll mm mn dp dh
  have tt : threshold u=threshold2 p:=by simp [threshold,threshold2,un,ul,ud,um]
  have frame (j : ℕ) (a : j≠107800) (b : j≠107700) (c : j≠114004) (d : j≠107701) (e : j≠107702) :
      f.indices j=s.indices j:=by simpa [u,setState,Function.update_of_ne,a,b,c] using valid.indices j d e
  rw [ul] at cap
  refine ⟨3+1+(4*halvingCount (threshold u)+16),_,execute_sequence _ _ _ _ _ _ _ start halt run,
    halted_sequence _ _ _ done,by omega,?_,?_,frame,?_,?_,?_,?_⟩
  · exact ⟨valid.positive,⟨_,valid.radius_zpow⟩,tt ▸ valid.feasible,tt ▸ valid.next_failure⟩
  · exact valid.memory
  · exact valid.reals _ (Or.inl (by decide))
  · change f.indices 107800=2
    simpa [u,setState] using valid.indices 107800 (by decide) (by decide)
  · change f.indices 107700=1
    simpa [u,setState] using valid.indices 107700 (by decide) (by decide)
  · change f.indices 114004=1
    simpa [u,setState] using valid.indices 114004 (by decide) (by decide)

#print axioms choose_correct
end NLARootDepthTwo
end
