import Fpu.FDiv.Impl.FDivV5

/-!
# Common multi-cycle divider controller

This file defines the three-state controller shared by all FDivMultiCycle
versions.  Version-specific files only choose the iteration cycle count and
the arithmetic result; the handshake and timing protocol is identical.
-/

namespace Fpu

/-- The three controller states of every FDivMultiCycle version. -/
inductive FDivMultiCycleState where
  | input
  | iterate
  | output
  deriving DecidableEq, Repr

/-- A multi-cycle divider controller state.  `result` is the response captured
when a request is accepted. -/
structure FDivMultiCycleMachine (f : Format) where
  state : FDivMultiCycleState
  iter : Nat
  result : Option (BitVec f.width × Flags)



namespace FDivMultiCycle

/-- Reset state: ready for a request. -/
def reset (f : Format) : FDivMultiCycleMachine f :=
  { state := .input, iter := 0, result := none }

/-- The input channel is ready exactly in the input state. -/
def ready (f : Format) (m : FDivMultiCycleMachine f) : Bool :=
  m.state == .input

/-- A response is valid exactly in the output state. -/
def valid (f : Format) (m : FDivMultiCycleMachine f) : Bool :=
  m.state == .output

/-- The response presented in the output state. -/
def response (f : Format) (m : FDivMultiCycleMachine f) :
    Option (BitVec f.width × Flags) :=
  if m.state == .output then m.result else none

/-- Accept one request while in the input state, capturing its result. -/
def accept (f : Format) (m : FDivMultiCycleMachine f)
    (res : BitVec f.width × Flags) : FDivMultiCycleMachine f :=
  if m.state == .input then
    { state := .iterate, iter := 0, result := some res }
  else
    m

/-- One quotient-iteration cycle.  The final cycle enters the output state. -/
def iterateStep (f : Format) (last : Nat) (m : FDivMultiCycleMachine f) :
    FDivMultiCycleMachine f :=
  if m.state == .iterate then
    if m.iter == last then
      { m with state := .output }
    else
      { m with iter := m.iter + 1 }
  else
    m

/-- The output state lasts exactly one cycle, then returns to input. -/
def leaveOutput (f : Format) (m : FDivMultiCycleMachine f) :
    FDivMultiCycleMachine f :=
  if m.state == .output then
    { state := .input, iter := 0, result := none }
  else
    m

/-- Run `n` iteration cycles. -/
def iterateN (f : Format) (last : Nat) : Nat → FDivMultiCycleMachine f →
    FDivMultiCycleMachine f
  | 0, m => m
  | n + 1, m => iterateN f last n (iterateStep f last m)

end FDivMultiCycle

end Fpu
