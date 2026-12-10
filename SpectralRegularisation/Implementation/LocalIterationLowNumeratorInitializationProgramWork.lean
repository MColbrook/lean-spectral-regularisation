module

public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorLayoutDataWork
public import SpectralRegularisation.Implementation.LocalIterationRectangularPaddingChoiceWork
public import SpectralRegularisation.Implementation.RootChargedChainEndpointWork

@[expose] public section

/-! Actual fixed factor initialization: save original input/precision/low
metadata and all temporary116xxx words, compute the entire arena layout
from d/r/F, publish its conservative frontier, and store zero in every
fresh arena word. Outer constants119093..119100 survive both internal
helpers' finer scratch frames. No source norm, rank or zero memory is
assumed. The full thin factor loop is a separate construction. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationLowNumeratorInitializationProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler

def saveAssignments : List Assignment := [
  .literal 119093 0,
  .literal 119094 1,
  .literal 119095 2,
  .literal 119096 4,
  .literal 119097 12,
  .literal 119098 20,
  .literal 119099 16,
  .literal 119100 128,
  .add 119000 0 119093,
  .add 119001 1 119093,
  .add 119010 15 119093,
  .add 119031 31 119093,
  .add 119045 4500 119093,
  .literal 119016 0,
  .literal 119018 0,
  .add 119119 19 119093,
  .add 119120 20 119093,
  .add 119121 21 119093,
  .add 119122 22 119093,
  .add 119123 23 119093,
  .add 119124 24 119093,
  .add 119125 25 119093,
  .add 119126 26 119093,
  .add 119127 27 119093,
  .add 119128 28 119093,
  .add 119129 29 119093,
  .add 119130 30 119093,
  .add 119131 31 119093,
  .add 119132 32 119093,
  .add 119133 33 119093,
  .add 119134 34 119093,
  .add 119135 35 119093,
  .add 119160 116060 119093,
  .add 119161 116061 119093,
  .add 119162 116062 119093,
  .add 119163 116063 119093,
  .add 119164 116064 119093,
  .add 119165 116065 119093,
  .add 119166 116066 119093,
  .add 119167 116067 119093,
  .add 119168 116068 119093,
  .add 119169 116069 119093,
  .add 119170 116070 119093,
  .add 119171 116071 119093,
  .add 119172 116072 119093,
  .add 119173 116073 119093,
  .add 119174 116074 119093,
  .add 119175 116075 119093,
  .add 119176 116076 119093,
  .add 119177 116077 119093,
  .add 119178 116078 119093,
  .add 119179 116079 119093,
  .add 119180 116080 119093,
  .add 119181 116081 119093,
  .add 119182 116082 119093,
  .add 119183 116083 119093,
  .add 119184 116084 119093,
  .add 119185 116085 119093,
  .add 119186 116086 119093,
  .add 119187 116087 119093,
  .add 119188 116088 119093,
  .add 119189 116089 119093,
  .add 119190 116090 119093,
  .add 119191 116091 119093,
  .add 119192 116092 119093]

def layoutAssignments : List Assignment := [
  .mul 119002 119000 119001,
  .mul 119003 119001 119001,
  .mul 119004 119002 119095,
  .mul 119005 119003 119095,
  .mul 119006 119000 119095,
  .mul 119007 119001 119095,
  .mul 119008 119000 119096,
  .add 119011 119031 119004,
  .add 119012 119011 119005,
  .add 119013 119012 119001,
  .add 119014 119013 119008,
  .add 119015 119014 119007,
  .add 119020 119015 119099,
  .add 119021 119020 119004,
  .add 119022 119021 119005,
  .add 119023 119022 119001,
  .add 119024 119023 119006,
  .add 119025 119024 119007,
  .add 119026 119025 119007,
  .add 119027 119026 119004,
  .add 119028 119027 119006,
  .add 119029 119028 119006,
  .add 119030 119029 119006,
  .add 119032 119030 119006,
  .add 119033 119032 119007,
  .add 119034 119033 119007,
  .add 119035 119034 119005,
  .add 119036 119035 119004,
  .add 119037 119036 119005,
  .add 119017 119037 119001,
  .add 119038 119017 119006,
  .add 119040 119038 119007,
  .add 119041 119040 119004,
  .mul 119042 119002 119097,
  .mul 119043 119003 119097,
  .mul 119044 119000 119098,
  .mul 119046 119001 119099,
  .add 119047 119031 119042,
  .add 119048 119047 119043,
  .add 119049 119048 119044,
  .add 119101 119049 119046,
  .add 119039 119101 119100,
  .sub 119102 119039 119031]

def zeroAssignments : List Assignment := [
  .add 0 119102 119093,
  .add 16 119031 119093,
  .add 31 119039 119093]


def sources : List Program := [program saveAssignments,program layoutAssignments,
  program zeroAssignments,NLAMemoryZero.zeroProgram]
def size : ℕ := (sources.map List.length).sum
def initializeProgram : Program := chainCode sources 0 size++[.halt]
def arenaWords (d r : ℕ) : ℕ := 12*(d*r)+12*(r*r)+20*d+16*r+128
def clock (d r : ℕ) : ℕ := 4*arenaWords d r+120

theorem assignment_lengths : saveAssignments.length=65 ∧ layoutAssignments.length=43 ∧
    zeroAssignments.length=3 := ⟨rfl,rfl,rfl⟩

theorem initialize_halted (s : MachineState) (hp : s.pc=size) : Halted initializeProgram s := by
  have h:=instruction_at_prefix (chainCode sources 0 size) [] .halt
  rw [chainCode_length] at h
  simpa only [Halted,initializeProgram,hp,size] using h

theorem chain_executes (initial final : MachineState) (ticks : ℕ) (hp : initial.pc=0)
    (he : ChainExecution sources initial ticks final) :
    execute initializeProgram ticks initial=some {final with pc:=size} :=
  NLARootChargedChainEndpoint.chain_executes sources size
    (by change (program saveAssignments :: _)≠[];intro h;cases h) initial final ticks hp he

end NLALocalIterationLowNumeratorInitializationProgram
end
