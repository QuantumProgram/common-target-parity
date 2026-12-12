import Mathlib

/-! Restoring parity networks on four control wires and one target.
A five-bit row holds the coefficients of the linear Boolean form on a wire. -/
namespace CommonTargetParity
open Finset

abbrev Mask := BitVec 5
abbrev Wire := Fin 5
abbrev Control := Fin 4
abbrev Frame := Wire → Mask
abbrev Gate := Wire × Wire

def target : Wire := 4
def initial (j : Wire) : Mask := 1 <<< j.val
def wanted : Finset Mask := {16, 19, 21, 22, 25, 26, 28, 31}

theorem wanted_iff_even_controls : ∀ w : Mask, w ∈ wanted ↔
    w.getLsbD 4 = true ∧ Even ((univ : Finset Control).filter (fun i => w.getLsbD i.val)).card := by
  decide

/-- A CNOT adds the control's parity row to the target's row in GF(2). -/
def step (f : Frame) (g : Gate) (j : Wire) : Mask :=
  if j = g.2 then f j ^^^ f g.1 else f j

def states (f : Frame) (gates : List Gate) : List Frame :=
  gates.scanl step f

def restores (gates : List Gate) : Prop := gates.foldl step initial = initial

def targetRows (gates : List Gate) : Finset Mask :=
  ((states initial gates).map fun f => f target).toFinset

def covers (gates : List Gate) : Prop := wanted ⊆ targetRows gates

def fixed (cs : List Control) : List Gate := cs.map fun i => (i.castSucc, target)

def move (s : Mask) (i : Control) : Mask := s ^^^ initial i.castSucc

private def withRow (s : Mask) : Frame := fun j => if j = target then s else initial j

private theorem fixed_step (s : Mask) (i : Control) :
    step (withRow s) (i.castSucc, target) = withRow (move s i) := by
  have h : i.castSucc ≠ target := by intro e; have := congrArg Fin.val e; simp [target] at this; omega
  funext j
  by_cases hj : j=target <;> simp [step,withRow,move,h,hj]

/-- The wanted post-step rows. A repeated visit contributes only once. -/
private def hits (s : Mask) : List Control → Finset Mask
  | [] => ∅
  | i::cs =>
    let t := move s i
    if t ∈ wanted then insert t (hits t cs) else hits t cs

private def finish (s : Mask) (cs : List Control) : Mask :=
  cs.foldl move s

private def walkRows (s : Mask) (cs : List Control) : List Mask :=
  cs.scanl move s

private theorem states_fixed (s : Mask) (cs : List Control) :
    states (withRow s) (fixed cs) = (walkRows s cs).map withRow := by
  induction cs generalizing s with
  | nil => rfl
  | cons i cs ih =>
    simp only [states,fixed,List.map_cons,List.scanl_cons,walkRows,fixed_step] at *
    exact congrArg (List.cons (withRow s)) (ih (move s i))

private theorem states_target (s : Mask) (cs : List Control) :
    ((states (withRow s) (fixed cs)).map fun f => f target) = walkRows s cs := by
  rw [states_fixed, List.map_map]
  simp [Function.comp_def,withRow]

private theorem finish_target (s : Mask) (cs : List Control) :
    (fixed cs).foldl step (withRow s) = withRow (finish s cs) := by
  induction cs generalizing s with
  | nil => rfl
  | cons i cs ih =>
    simp only [fixed,List.map_cons,List.foldl_cons,fixed_step] at *
    exact ih (move s i)

private theorem hits_rows (s : Mask) (cs : List Control) :
    ((walkRows s cs).toFinset ∩ wanted) =
      if s ∈ wanted then insert s (hits s cs) else hits s cs := by
  induction cs generalizing s with
  | nil => by_cases hs : s ∈ wanted <;> simp [walkRows,hits,hs]
  | cons i cs ih =>
    have eq : walkRows s (i::cs) = s :: walkRows (move s i) cs := rfl
    rw [eq, List.toFinset_cons, Finset.inter_insert, ih]
    by_cases hs : s ∈ wanted <;> by_cases ht : move s i ∈ wanted <;> simp [hits,hs,ht]

private theorem finish_mem_hits {s : Mask} {cs : List Control} (hn : cs ≠ [])
    (h : finish s cs ∈ wanted) : finish s cs ∈ hits s cs := by
  induction cs generalizing s with
  | nil => exact (hn rfl).elim
  | cons i cs ih =>
    change finish (move s i) cs ∈ wanted at h
    change finish (move s i) cs ∈ _
    cases cs with
    | nil =>
      change move s i ∈ wanted at h
      simp [finish,hits,h]
    | cons j js =>
      have hm := ih (by simp) h
      change _ ∈ (if move s i ∈ wanted then insert (move s i) (hits (move s i) (j::js))
        else hits (move s i) (j::js))
      split
      · exact Finset.mem_insert_of_mem hm
      · exact hm

/-- No two adjacent vertices of the four-dimensional control cube are wanted. -/
private theorem no_adjacent : ∀ (s : Mask) (i : Control), s ∈ wanted → move s i ∉ wanted := by
  decide

/-- A visit uses two steps when the starting vertex is wanted. With another
starting vertex only the first visit can be reached in one step. -/
private theorem hit_budget (s : Mask) (cs : List Control) :
    2 * (hits s cs).card ≤ cs.length + if s ∈ wanted then 0 else 1 := by
  induction cs generalizing s with
  | nil => simp [hits]
  | cons i cs ih =>
    have hh := ih (move s i)
    by_cases ht : move s i ∈ wanted
    · have hs : s ∉ wanted := fun h => no_adjacent s i h ht
      have hi := Finset.card_insert_le (move s i) (hits (move s i) cs)
      simp [hits,ht,hs] at hh ⊢
      omega
    · simp [hits,ht] at hh ⊢
      split <;> omega

theorem fixed_target_lower (cs : List Control) (hr : restores (fixed cs))
    (hc : covers (fixed cs)) : 16 ≤ cs.length := by
  have hinit : withRow 16 = initial := by decide
  have hs : finish 16 cs = 16 := by
    have h := congrFun (finish_target 16 cs) target
    rw [hinit] at h
    change (fixed cs).foldl step initial = initial at hr
    rw [hr] at h
    simpa [withRow,target,initial] using h.symm
  have hrow : wanted ⊆ (walkRows 16 cs).toFinset := by
    unfold covers targetRows at hc
    rw [← hinit, states_target] at hc
    exact hc
  have hn : cs ≠ [] := by
    intro he
    subst cs
    have h := hrow (show (19:Mask) ∈ wanted by decide)
    revert h
    decide
  have hex : finish 16 cs ∈ wanted := by rw [hs]; decide
  have hm := finish_mem_hits hn hex
  rw [hs] at hm
  have eq := hits_rows 16 cs
  rw [if_pos (show (16:Mask) ∈ wanted by decide),Finset.insert_eq_of_mem hm,
    Finset.inter_eq_right.mpr hrow] at eq
  have hb := hit_budget 16 cs
  rw [← eq,if_pos (show (16:Mask) ∈ wanted by decide)] at hb
  have hw : wanted.card = 8 := by decide
  omega

/-- The usual parity-network criterion allows each requested parity to
appear on any wire at any time, including the initial and final frames. -/
def coversAnywhere (gates : List Gate) : Prop :=
  ∀ w ∈ wanted, ∃ f ∈ states initial gates, ∃ j, f j = w

theorem fixed_lower_any_wire (cs : List Control) (hr : restores (fixed cs))
    (hc : coversAnywhere (fixed cs)) : 16 ≤ cs.length := by
  apply fixed_target_lower cs hr
  intro w hw
  obtain ⟨f,hf,j,hj⟩ := hc w hw
  have hinit : withRow 16 = initial := by decide
  rw [← hinit,states_fixed] at hf
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hf
  have hcontrol : ∀ j : Wire, j ≠ target → initial j ∉ wanted := by decide
  have htarget : j=target := by
    by_contra he
    exact hcontrol j he (by simpa [← hj,withRow,he] using hw)
  unfold targetRows
  rw [← hinit,states_target]
  simpa [← hj,htarget,withRow] using hs

def gray16 : List Control := [0,1,0,2,0,1,0,3,0,1,0,2,0,1,0,3]

theorem fixed_target_attains :
    gray16.length = 16 ∧ restores (fixed gray16) ∧ covers (fixed gray16) := by
  unfold restores covers
  decide

def prepare : List Gate := [(3,0),(3,1),(3,2)]
def inner : List Control := [0,1,0,2,0,1,0,2]
def free14 := prepare ++ fixed inner ++ prepare.reverse

theorem unrestricted_witness :
    free14.length = 14 ∧ restores free14 ∧ covers free14 := by
  unfold restores covers
  decide

theorem free14_legal : ∀ g ∈ free14, g.1 ≠ g.2 := by decide

#print axioms fixed_lower_any_wire
#print axioms fixed_target_lower
#print axioms fixed_target_attains
#print axioms unrestricted_witness
end CommonTargetParity
