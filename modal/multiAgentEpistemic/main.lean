/-!
# Multi-agent epistemic logic: the Case of the Stolen Bike

A bike is stolen outside a café. Alice saw it through the café window; Bob was at
the bus stop outside. Their stories don't match. We model the situation as a
Kripke model and ask modal questions about it.

1. Syntax     — agents, atomic facts, modal formulas
2. Semantics  — Kripke models and when a formula is true at a world
3. Frames     — checking properties of the accessibility relation
4. Scenario   — the possible worlds, what each witness could see, what each said
5. Analysis   — the report printed by `main`
6. Theorems   — modal axioms proved for *every* model whose frame has the right shape

Put the cursor on `#eval main` at the bottom to see the report in the infoview, or
run `lean main.lean` in a terminal. (`lean --run` would print it twice: once from
`#eval`, once from `main`.)
-/

/-! ## 1. Syntax -/

inductive Agent where
  | alice | bob
  deriving DecidableEq, Repr

namespace Agent
def all : List Agent := [alice, bob]
def name : Agent → String
  | alice => "Alice"
  | bob   => "Bob"
end Agent

/-- The basic facts about the event. Each one is either true or false in a given world. -/
inductive Atom where
  | redHood     -- the thief wore a red hood (otherwise blue)
  | fledNorth   -- the thief fled north (otherwise south)
  | accomplice  -- a lookout was waiting around the corner
  | raining     -- it was raining
  deriving DecidableEq, Repr

namespace Atom
def all : List Atom := [redHood, fledNorth, accomplice, raining]
def name : Atom → String
  | redHood    => "redHood"
  | fledNorth  => "fledNorth"
  | accomplice => "accomplice"
  | raining    => "raining"
end Atom

/-- Formulas: propositional logic plus modal operators. -/
inductive Form where
  | atom   : Atom → Form
  | top    : Form                   -- ⊤
  | neg    : Form → Form            -- ¬φ
  | and    : Form → Form → Form     -- φ ∧ ψ
  | or     : Form → Form → Form     -- φ ∨ ψ
  | imp    : Form → Form → Form     -- φ → ψ
  | box    : Agent → Form → Form    -- □ₐφ : "a knows φ" (or "a believes φ")
  | dist   : Form → Form            -- D φ : distributed knowledge — pool everything everyone has
  | common : Form → Form            -- C φ : common knowledge — everyone knows that everyone knows that …
  deriving Repr

namespace Form
def bot : Form := .neg .top
/-- ◇ is the dual of □: "a considers φ possible" = "a doesn't know ¬φ". -/
def dia (a : Agent) (φ : Form) : Form := .neg (.box a (.neg φ))
/-- E φ : everyone in the group knows φ. -/
def everyone (φ : Form) : Form := .and (.box .alice φ) (.box .bob φ)

def toStr : Form → String
  | .atom p              => p.name
  | .top                 => "⊤"
  | .neg .top            => "⊥"
  | .neg (.box a (.neg φ)) => s!"◇[{a.name}]{φ.toStr}"
  | .neg φ               => s!"¬{φ.toStr}"
  | .and φ ψ             => s!"({φ.toStr} ∧ {ψ.toStr})"
  | .or φ ψ              => s!"({φ.toStr} ∨ {ψ.toStr})"
  | .imp φ ψ             => s!"({φ.toStr} → {ψ.toStr})"
  | .box a φ             => s!"□[{a.name}]{φ.toStr}"
  | .dist φ              => s!"D {φ.toStr}"
  | .common φ            => s!"C {φ.toStr}"

instance : ToString Form := ⟨toStr⟩
end Form

instance : Coe Atom Form := ⟨Form.atom⟩
prefix:max "∼"  => Form.neg
infixl:35 " ⋀ " => Form.and
infixl:30 " ⋁ " => Form.or
infixr:25 " ⟹ " => Form.imp
notation:max "□[" a "] " φ:max => Form.box a φ
notation:max "◇[" a "] " φ:max => Form.dia a φ

/-! ## 2. Semantics: Kripke models

A Kripke model is a set of possible worlds, an accessibility relation for each
agent, and a valuation saying which atoms are true where. `acc a w v` means:
"if the real world is `w`, agent `a` can't rule out that it's actually `v`."
-/

structure Model (W : Type) where
  worlds : List W
  acc    : Agent → W → W → Bool
  val    : W → Atom → Bool

namespace Model
variable {W : Type} [DecidableEq W]

/-- All worlds one step away from `S`, along any agent's relation. -/
def step (M : Model W) (S : List W) : List W :=
  M.worlds.filter fun v => S.any fun u => Agent.all.any fun a => M.acc a u v

/-- Keep adding neighbours until nothing new turns up. -/
def reachFrom (M : Model W) : Nat → List W → List W
  | 0, S => S
  | n + 1, S =>
    let new := (M.step S).filter (fun v => !S.contains v)
    if new.isEmpty then S else M.reachFrom n (S ++ new)

/-- Worlds reachable from `w` in one or more steps, mixing agents freely. -/
def reach (M : Model W) (w : W) : List W :=
  M.reachFrom M.worlds.length (M.step [w])

/-- `M.sat w φ`: formula `φ` is true at world `w` of model `M`. -/
def sat (M : Model W) : W → Form → Bool
  | w, .atom p   => M.val w p
  | _, .top      => true
  | w, .neg φ    => !M.sat w φ
  | w, .and φ ψ  => M.sat w φ && M.sat w ψ
  | w, .or φ ψ   => M.sat w φ || M.sat w ψ
  | w, .imp φ ψ  => !M.sat w φ || M.sat w ψ
  -- □ₐφ: φ holds in every world `a` can't rule out.
  | w, .box a φ  => M.worlds.all fun v => !M.acc a w v || M.sat v φ
  -- D φ: φ holds in every world *no* agent can rule out (intersect their relations).
  | w, .dist φ   => M.worlds.all fun v => !(Agent.all.all fun a => M.acc a w v) || M.sat v φ
  -- C φ: φ holds in every world reachable by any chain of agents' relations.
  | w, .common φ => (M.reach w).all fun v => M.sat v φ

/-! ## 3. Frame properties

Which axioms hold depends on the *shape* of the accessibility relation (the "frame"),
not on what the atoms say. These check the shape on our finite list of worlds.
-/

def isReflexive (M : Model W) (a : Agent) : Bool :=
  M.worlds.all fun w => M.acc a w w
def isSerial (M : Model W) (a : Agent) : Bool :=
  M.worlds.all fun w => M.worlds.any fun v => M.acc a w v
def isSymmetric (M : Model W) (a : Agent) : Bool :=
  M.worlds.all fun w => M.worlds.all fun v => !M.acc a w v || M.acc a v w
def isTransitive (M : Model W) (a : Agent) : Bool :=
  M.worlds.all fun u => M.worlds.all fun v => M.worlds.all fun x =>
    !(M.acc a u v && M.acc a v x) || M.acc a u x
def isEuclidean (M : Model W) (a : Agent) : Bool :=
  M.worlds.all fun u => M.worlds.all fun v => M.worlds.all fun x =>
    !(M.acc a u v && M.acc a u x) || M.acc a v x

/-- Name the modal logic this agent's relation validates. -/
def logicName (M : Model W) (a : Agent) : String :=
  if M.isReflexive a && M.isEuclidean a then "S5  (knowledge)"
  else if M.isSerial a && M.isTransitive a && M.isEuclidean a then "KD45 (belief)"
  else if M.isReflexive a && M.isTransitive a then "S4"
  else if M.isReflexive a then "T"
  else if M.isSerial a then "KD"
  else "K"

end Model

/-! ## 4. The scenario -/

/-- A possible world is one full answer to "what happened?". There are 2⁴ = 16 of them. -/
structure World where
  redHood    : Bool
  fledNorth  : Bool
  accomplice : Bool
  raining    : Bool
  deriving DecidableEq, Repr

namespace World
def val (w : World) : Atom → Bool
  | .redHood    => w.redHood
  | .fledNorth  => w.fledNorth
  | .accomplice => w.accomplice
  | .raining    => w.raining

def all : List World :=
  let bs := [false, true]
  bs.flatMap fun r => bs.flatMap fun n => bs.flatMap fun a => bs.map fun rn => ⟨r, n, a, rn⟩

def describe (w : World) : String :=
  let hood := if w.redHood then "red" else "blue"
  let dir  := if w.fledNorth then "north" else "south"
  let acc  := if w.accomplice then "accomplice" else "no accomplice"
  let rain := if w.raining then "raining" else "dry"
  s!"{hood} hood, fled {dir}, {acc}, {rain}"
end World

open Agent Atom

/-! ### What each witness could see → the knowledge model

Two worlds are indistinguishable to a witness if everything they could observe is
the same in both. "Looks the same" is an equivalence relation, which gives S5.
-/

/-- Could agent `a`, in world `w`, see whether `p` was true? -/
def canSee : Agent → World → Atom → Bool
  | alice, w, redHood    => !w.raining   -- rain on the café window hides colours
  | alice, _, fledNorth  => true         -- the window faces the street
  | alice, _, accomplice => false        -- the lookout was around the corner
  | alice, _, raining    => true
  | bob,   _, redHood    => true         -- Bob stood next to the bike rack
  | bob,   _, fledNorth  => false        -- a bus pulled in and blocked his view
  | bob,   _, accomplice => true
  | bob,   _, raining    => true

def observation (a : Agent) (w : World) : List (Option Bool) :=
  Atom.all.map fun p => if canSee a w p then some (w.val p) else none

def seen : Model World where
  worlds  := World.all
  acc a w v := observation a w == observation a v
  val     := World.val

/-! ### What each witness said → the belief model

A world is accessible for a witness when it fits their account. This
doesn't depend on which world is real, and a witness can be wrong, so the relation is
not reflexive: KD45, the logic of belief.
-/

structure Claim where
  atom  : Atom
  value : Bool
  deriving DecidableEq, Repr

def Claim.toForm (c : Claim) : Form := if c.value then c.atom else ∼c.atom
def Claim.toStr (c : Claim) : String := c.toForm.toStr

def testimony : Agent → List Claim
  | alice => [⟨redHood, true⟩, ⟨fledNorth, true⟩, ⟨accomplice, false⟩, ⟨raining, true⟩]
  | bob   => [⟨redHood, false⟩, ⟨accomplice, true⟩, ⟨raining, true⟩]

def said : Model World where
  worlds  := World.all
  acc a _ v := (testimony a).all fun c => v.val c.atom == c.value
  val     := World.val

/-- What really happened, revealed at the end by CCTV footage. -/
def cctv : World := { redHood := false, fledNorth := true, accomplice := true, raining := true }

/-! ## 5. Analysis -/

def knowsWhether (a : Agent) (p : Atom) : Form := □[a] p ⋁ □[a] ∼p

def claimOf (a : Agent) (p : Atom) : Option Bool :=
  ((testimony a).find? (·.atom == p)).map (·.value)

def agreed : List Claim := (testimony alice).filter (testimony bob).contains

def conflicts : List Atom :=
  Atom.all.filter fun p =>
    match claimOf alice p, claimOf bob p with
    | some x, some y => x != y
    | _, _ => false

/-- Was `a` in a position to know whether claim `c` was true? We check this in every
    world where the facts both witnesses agree on hold, so the CCTV isn't needed. -/
def reliable (a : Agent) (c : Claim) : Bool :=
  (World.all.filter fun w => agreed.all fun c' => seen.sat w c'.toForm).all
    fun w => seen.sat w (knowsWhether a c.atom)

def reliableClaims : List Claim :=
  Agent.all.flatMap fun a => (testimony a).filter (reliable a)

/-- The worlds consistent with every reliable claim. -/
def reconstruction : List World :=
  World.all.filter fun w => reliableClaims.all fun c => w.val c.atom == c.value

/-- Statements about who knew what, checked at the real world in the knowledge model. -/
def perceptionFacts : List (String × Form) :=
  [ ("Alice knows the thief fled north",                □[alice] fledNorth),
    ("Bob knows which way the thief fled",              knowsWhether bob fledNorth),
    ("Bob knows that Alice knows which way",            □[bob] (knowsWhether alice fledNorth)),
    ("Bob knows the hood wasn't red",                   □[bob] ∼redHood),
    ("Alice knows whether the hood was red",            knowsWhether alice redHood),
    ("Bob knows Alice couldn't tell the hood colour",   □[bob] ∼(knowsWhether alice redHood)),
    ("Alice knows Bob could tell the hood colour",      □[alice] (knowsWhether bob redHood)),
    ("Alice considers an accomplice possible",          ◇[alice] accomplice),
    ("Everyone knows it was raining",                   .everyone raining),
    ("It is common knowledge that it was raining",      .common raining),
    ("It is common knowledge the thief fled north",     .common fledNorth),
    ("Pooled, they know there was an accomplice",       .dist accomplice) ]

def mark (b : Bool) : String := if b then "✓" else "✗"
def pad (s : String) (n : Nat) : String := s.pushn ' ' (n - s.length)

def frameLine (M : Model World) (a : Agent) : String :=
  s!"  {pad a.name 6} reflexive {mark (M.isReflexive a)}  serial {mark (M.isSerial a)}  " ++
  s!"symmetric {mark (M.isSymmetric a)}  transitive {mark (M.isTransitive a)}  " ++
  s!"euclidean {mark (M.isEuclidean a)}   ⇒ {M.logicName a}"

def report : List String :=
  let claims (a : Agent) := ", ".intercalate ((testimony a).map Claim.toStr)
  let list (xs : List String) := if xs.isEmpty then "nothing" else ", ".intercalate xs
  [ "══════════ The Case of the Stolen Bike ══════════", "",
    "WHAT THEY SAID",
    s!"  Alice: {claims alice}",
    s!"  Bob:   {claims bob}",
    s!"  They agree on:      {list (agreed.map Claim.toStr)}",
    s!"  They contradict on: {list (conflicts.map Atom.name)}", "",
    "BELIEF MODEL ('said'): accessible = compatible with the witness's account",
    frameLine said alice, frameLine said bob,
    s!"  Alice's story is self-consistent  ◇[Alice]⊤ : {said.sat cctv (◇[alice] .top)}",
    s!"  Bob's story is self-consistent    ◇[Bob]⊤   : {said.sat cctv (◇[bob] .top)}",
    s!"  Pooled, the stories are absurd    D ⊥       : {said.sat cctv (.dist .bot)}",
    "  (If D ⊥ holds, the pooled testimony 'proves' anything, so something has to go.)", "",
    "KNOWLEDGE MODEL ('seen'): accessible = looks the same to the witness",
    frameLine seen alice, frameLine seen bob,
    "  Could each witness have known what they claimed?" ] ++
  (Agent.all.flatMap fun a => (testimony a).map fun c =>
    s!"    {pad a.name 6} {pad c.toStr 12} " ++
    (if reliable a c then "✓ yes" else "⚠ no — couldn't have seen this")) ++
  [ s!"  Keeping only the claims they could know leaves {reconstruction.length} possible world(s):" ] ++
  reconstruction.map (s!"    → {·.describe}") ++
  [ "", "CCTV FOOTAGE",
    s!"  What really happened: {cctv.describe}",
    s!"  Reconstruction matches: {mark (reconstruction == [cctv])}" ] ++
  (Agent.all.flatMap fun a => (testimony a).filterMap fun c =>
    if cctv.val c.atom == c.value then none
    else some s!"  {a.name} believed {c.toStr}, but it was false.") ++
  [ s!"  So □[Alice]redHood → redHood fails at the real world: {!said.sat cctv (□[alice] redHood ⟹ redHood)}",
    "  Axiom T (□φ → φ) holds for knowledge but not for belief.", "",
    "WHO KNEW WHAT (knowledge model, at the real world)" ] ++
  perceptionFacts.map fun (desc, φ) => s!"  {mark (seen.sat cctv φ)} {pad desc 48} {φ}"

def main : IO Unit := report.forM IO.println

/-! ## 6. Theorems

The report checks one model. These hold for *every* Kripke model, or for every model
whose frame has a given property. That is what ties frame shapes to axioms.
-/

namespace Model
variable {W : Type} [DecidableEq W] (M : Model W) {w : W} {a : Agent} {φ ψ : Form}

private theorem bool_imp (x y : Bool) : (!x || y) = true ↔ (x = true → y = true) := by
  cases x <;> simp

theorem sat_imp : M.sat w (φ ⟹ ψ) = true ↔ (M.sat w φ = true → M.sat w ψ = true) := by
  simp only [sat, bool_imp]

theorem sat_box :
    M.sat w (□[a] φ) = true ↔ ∀ v ∈ M.worlds, M.acc a w v = true → M.sat v φ = true := by
  simp only [sat, List.all_eq_true, bool_imp]

theorem sat_dia :
    M.sat w (◇[a] φ) = true ↔ ∃ v ∈ M.worlds, M.acc a w v = true ∧ M.sat v φ = true := by
  simp [Form.dia, sat]

theorem sat_dist : M.sat w (.dist φ) = true ↔
    ∀ v ∈ M.worlds, (∀ b ∈ Agent.all, M.acc b w v = true) → M.sat v φ = true := by
  simp only [sat, List.all_eq_true, bool_imp]

/-- **K**: true in every model. Knowledge is closed under modus ponens. -/
theorem axiom_K : M.sat w (□[a] (φ ⟹ ψ) ⟹ (□[a] φ ⟹ □[a] ψ)) = true := by
  simp only [sat_imp, sat_box]
  intro hImp hφ v hv hacc
  exact hImp v hv hacc (hφ v hv hacc)

/-- **T** (reflexive frames): what is known is true. -/
theorem axiom_T (refl : ∀ v ∈ M.worlds, M.acc a v v = true) (hw : w ∈ M.worlds) :
    M.sat w (□[a] φ ⟹ φ) = true := by
  simp only [sat_imp, sat_box]
  intro h
  exact h w hw (refl w hw)

/-- **D** (serial frames): beliefs are consistent. You can't believe both φ and ¬φ. -/
theorem axiom_D (serial : ∀ v ∈ M.worlds, ∃ u ∈ M.worlds, M.acc a v u = true)
    (hw : w ∈ M.worlds) : M.sat w (□[a] φ ⟹ ◇[a] φ) = true := by
  rw [sat_imp, sat_box, sat_dia]
  intro h
  obtain ⟨u, hu, hacc⟩ := serial w hw
  exact ⟨u, hu, hacc, h u hu hacc⟩

/-- **4** (transitive frames): positive introspection. If you know φ, you know you know it. -/
theorem axiom_4
    (trans : ∀ u ∈ M.worlds, ∀ v ∈ M.worlds, ∀ x ∈ M.worlds,
      M.acc a u v = true → M.acc a v x = true → M.acc a u x = true)
    (hw : w ∈ M.worlds) : M.sat w (□[a] φ ⟹ □[a] □[a] φ) = true := by
  simp only [sat_imp, sat_box]
  intro h v hv hwv x hx hvx
  exact h x hx (trans w hw v hv x hx hwv hvx)

/-- Group knowledge: anything one member knows is distributed knowledge. -/
theorem box_imp_dist : M.sat w (□[a] φ ⟹ .dist φ) = true := by
  rw [sat_imp, sat_box, sat_dist]
  intro h v hv hall
  exact h v hv (hall a (by cases a <;> simp [Agent.all]))

/-! ### Exercises (uncomment and prove)

* **5** (euclidean frames), negative introspection. If you consider φ possible, you know you do:
  `theorem axiom_5 (eucl : ∀ u ∈ M.worlds, ∀ v ∈ M.worlds, ∀ x ∈ M.worlds,
      M.acc a u v = true → M.acc a u x = true → M.acc a v x = true)
    (hw : w ∈ M.worlds) : M.sat w (◇[a] φ ⟹ □[a] ◇[a] φ) = true := by sorry`
* **B** (symmetric frames). If φ is true, you know you consider it possible:
  `theorem axiom_B (symm : ∀ u ∈ M.worlds, ∀ v ∈ M.worlds,
      M.acc a u v = true → M.acc a v u = true)
    (hw : w ∈ M.worlds) : M.sat w (φ ⟹ □[a] ◇[a] φ) = true := by sorry`
  Hint for 5 and B: `rw [sat_imp, sat_box]`, then `intro`, then use `sat_dia`.
* Dual: `M.sat w (◇[a] φ) = M.sat w (∼□[a] ∼φ)` (easy: it's the definition!)
-/

end Model

/-! ### Facts about this scenario, checked by the kernel -/

/-- Everything a witness *knows* is true: the knowledge model is reflexive, so axiom T applies. -/
theorem seen_factive (a : Agent) (φ : Form) (w : World) (hw : w ∈ seen.worlds) :
    seen.sat w (□[a] φ ⟹ φ) = true :=
  seen.axiom_T (fun v _ => by simp [seen]) hw

-- What a witness *claims* need not be true: the belief model isn't reflexive, and T fails.
example : said.isReflexive alice = false := by decide
example : said.sat cctv (□[alice] redHood ⟹ redHood) = false := by decide

-- A nested modality: Bob knows that Alice couldn't tell the hood colour.
example : seen.sat cctv (□[bob] ∼(knowsWhether alice redHood)) = true := by decide

#eval main
