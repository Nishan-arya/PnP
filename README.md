# CS6225 Coq/Rocq Study Guide — Weeks 1–6

> A structured preparation guide connecting lecture material with Software Foundations (Volume 1).

---

## Tactics Reference — Cumulative Progression

This table shows when each tactic is introduced and how later tactics **subsume** earlier manual work.

| Tactic | Introduced | What it does | Replaces / Improves on |
|---|---|---|---|
| `simpl` | W1 | Unfolds/reduces function definitions | — (foundational) |
| `reflexivity` | W1 | Proves `x = x` | — (foundational) |
| `intros` | W1 | Moves ∀-bound vars / hypotheses into context | — (foundational) |
| `rewrite` | W1 | Substitutes using an equality hypothesis | — (foundational) |
| `destruct` | W1 | Case analysis on constructors | — (foundational) |
| `induction` | W2 | Structural induction (generates IH) | Replaces infinite chains of `destruct` |
| `assert` | W2 | Prove a helper lemma inline | — |
| `replace` | W2 | Selectively rewrite a sub-term | More targeted than `rewrite` when multiple matches exist |
| `apply` | W4 | Match goal against hypothesis/lemma | Replaces `rewrite` + `reflexivity` when goal = conclusion of hyp |
| `apply ... with` | W4 | `apply` with explicit instantiation of hidden vars | — |
| `symmetry` | W4 | Flip `a = b` to `b = a` | Eliminates manual `rewrite <-` gymnastics |
| `injection` | W4 | Extract equalities from injective constructors | Replaces manual `assert` + `pred`/projection tricks (see W4 `S_injective`) |
| `f_equal` | W4 | Reduce `f x = f y` to `x = y` | Replaces `rewrite H; reflexivity` pattern |
| `discriminate` | W4 | Discharge absurd equalities between different constructors | Replaces impossible `destruct` branches |
| `apply ... in` | W4 | Forward reasoning: transform a hypothesis | Replaces manual `assert` + `rewrite` chains |
| `specialize` | W4 | Instantiate a ∀ in a hypothesis | — |
| `generalize dependent` | W4 | Move var back to goal (re-generalize) | Fixes "too early `intros`" problems |
| `unfold` | W4 | Expand a `Definition` | `simpl` won't always unfold `Definition`s |
| `split` | W5 | Prove a conjunction `P ∧ Q` | — |
| `left` / `right` | W5 | Choose branch of a disjunction `P ∨ Q` | — |
| `exists` | W5 | Provide witness for `∃ x, P x` | — |
| `exfalso` | W5 | Change goal to `False` | — |
| `inversion` | W5 | Smart `destruct` on inductive **propositions** — auto-applies `injection` + `discriminate` | **Replaces** manual `destruct` + `injection` + `discriminate` combo |
| `subst` | W6 | Substitute all `x = e` hypotheses automatically | Replaces chains of `rewrite` |
| `constructor` | W6 | Auto-find matching inductive constructor | Replaces manual `apply E_ANum` etc. |
| `;` (semicolon) | W6 | Apply tactic to **all** generated subgoals | Replaces repetitive identical tactics |
| `try` | W6 | Attempt tactic; succeed silently if it fails | Makes `;` chains robust |
| `assumption` | W6 | Match goal with any hypothesis | Replaces `apply H` when obvious |
| `remember` | W6 | Name a complex term to preserve structure in `induction`/`destruct` | — |

---

## Week 1 — Foundations: Data Types, Functions, Basic Proofs

### SF Reference
- [Basics.v](file:///wsl.localhost/Ubuntu/home/n_ary/rocq/software_foundations/Soft_foundation_vol1/Basics.v)

### Concepts Introduced

1. **Gallina** — Rocq's core functional specification language. Even basic types like `bool` and `nat` are user-defined.
2. **Inductive types** — Simple enumerations (`day`, `bool`), compound types (`color` with `primary : rgb → color`), and recursive types (`nat`).
3. **Pattern matching** — `match ... with ... end`. Wildcards `_` for catch-all.
4. **If-then-else** — Sugar for 2-constructor pattern matching (first constructor → true branch).
5. **Recursive functions** — `Fixpoint` keyword. All functions must be **total** (terminate on all inputs). Rocq checks that recursive calls are on a **structurally smaller** argument.
6. **Proofs** — `Theorem`, `Lemma`, `Example` introduce proof obligations solved between `Proof.` and `Qed.`.

### Key Tactics & Syntax

#### `simpl`
Reduces function applications using their definitions.
```coq
Theorem plus_1_1 : 1 + 1 = 2.
Proof. simpl. reflexivity. Qed.
```
**Proof state transformation:**
```
Goal: 1 + 1 = 2
  ──simpl──▶
Goal: 2 = 2
  ──reflexivity──▶
No more subgoals.
```

#### `reflexivity`
Proves any goal of the form `x = x`. Also does some simplification automatically.

#### `intros`
Moves universally quantified variables and implication antecedents from the goal into the context.
```coq
(* Before intros: *)  Goal: forall n m : nat, n = m -> n + n = m + m
(* After intros n m H: *)  Context: n, m : nat; H : n = m  |  Goal: n + n = m + m
```

#### `rewrite`
Uses an equality hypothesis to substitute in the goal.
```coq
rewrite -> H.   (* replaces LHS of H with RHS in goal *)
rewrite <- H.   (* replaces RHS of H with LHS in goal *)
```

**Example — `plus_id_example`:**
```coq
Theorem plus_id_example : forall n m: nat, n = m -> n + n = m + m.
Proof. intros n m H. rewrite <- H. reflexivity. Qed.
```
Step-by-step:
```
Context: H : n = m   |  Goal: n + n = m + m
  ──rewrite <- H──▶    (* replaces m with n using H *)
Context: H : n = m   |  Goal: n + n = n + n
  ──reflexivity──▶
No more subgoals.
```

#### `destruct`
Case analysis — splits a value into all its possible constructors.
```coq
destruct n as [| m] eqn:E.
(*  Case n = 0:  E : n = 0     *)
(*  Case n = S m:  E : n = S m *)
```
- `as [| m]` — intro pattern: first case has no args (O), second has one (S m).
- `eqn:E` — records which case we are in as hypothesis E.

**Bullet markers** (`-`, `+`, `*`, `--`, `++`, etc.) separate sub-goals.

**Example — `plus_1_neq_0`:**
```coq
Theorem plus_1_neq_0 : forall n : nat, (n + 1) =? 0 = false.
Proof.
  intros n. destruct n as [| m] eqn:E.
  - simpl. reflexivity.    (* n = 0: (0+1) =? 0 simplifies to false *)
  - simpl. reflexivity.    (* n = S m: (S m + 1) =? 0 simplifies to false *)
Qed.
```

### Practice Exercises

1. Define `prev_working_day : day → day` (inverse of `next_working_day`).
2. Write a recursive `odd` without using `even`.
3. Prove: `forall n m : nat, m + (n * m) = (S n) * m`.
4. Prove: `forall b : bool, orb true b = true`.
5. Prove: `forall b1 b2 : bool, orb b1 b2 = orb b2 b1` (use nested `destruct`).

---

## Week 2 — Induction & Structural Reasoning

### SF Reference
- [Induction.v](file:///wsl.localhost/Ubuntu/home/n_ary/rocq/software_foundations/Soft_foundation_vol1/Induction.v)

### Concepts Introduced

1. **Why `destruct` isn't enough** — For `n + 0 = n`, destructing `n` into `O | S n'` leaves `S n' + 0 = S n'`, which still has an unknown `n'`. We'd need infinite destructs.
2. **Mathematical induction on `nat`** — Base case `P(O)` + inductive case `P(n') → P(S n')` ⟹ `∀n, P(n)`.
3. **Structural induction on trees** — Same principle on any recursive inductive type.
4. **The `assert` tactic** — Prove a sub-lemma in-line.
5. **The `replace` tactic** — Selectively rewrite a specific sub-expression.
6. **Case study: arithmetic/boolean expressions** — Define `aexp`, `bexp` as inductive types, write evaluators, prove an optimizer sound.

### Key Tactics & Syntax

#### `induction`
```coq
induction n as [| n' IHn'].
(* Base case: n = 0 *)
(* Inductive case: n = S n', with IHn' : P(n') in context *)
```
**Why it's powerful:** It gives you an induction hypothesis `IHn'` that `destruct` never provides.

**Example — `add_0`:**
```coq
Theorem add_0: forall n:nat, n + 0 = n.
Proof. intros n. induction n as [|n' IHn'].
  - reflexivity.               (* 0 + 0 = 0 by simpl *)
  - simpl. rewrite IHn'. reflexivity.  (* S n' + 0 = S (n' + 0) ──IH──▶ S n' *)
Qed.
```
Step-by-step (inductive case):
```
Context: IHn' : n' + 0 = n'   |  Goal: S n' + 0 = S n'
  ──simpl──▶
Context: IHn' : n' + 0 = n'   |  Goal: S (n' + 0) = S n'
  ──rewrite IHn'──▶
Context: IHn' : n' + 0 = n'   |  Goal: S n' = S n'
  ──reflexivity──▶  ✓
```

#### `assert`
Prove a helper fact inline, then use it.
```coq
assert (H: forall n:nat, eqb n n = true).
{ induction n as [|n' IHn'].  (* proof of the assertion *)
  - reflexivity.
  - simpl. rewrite IHn'. reflexivity. }
rewrite H. reflexivity.
```

#### `replace`
When `rewrite` would change the wrong occurrence:
```coq
replace (b+c+d) with (b+(c+d)).
- (* now use the replaced form *)
- rewrite add_assoc. reflexivity.  (* prove replacement is valid *)
```

### The Power Upgrade: `induction` vs `destruct`

| Situation | `destruct` | `induction` |
|---|---|---|
| `negb (negb b) = b` | ✓ (2 cases) | Overkill |
| `n + 0 = n` | ✗ (leaves unknown `n'`) | ✓ (IH handles `n'`) |
| `n + m = m + n` | ✗ | ✓ |
| Binary tree properties | ✗ | ✓ (IH on left/right subtrees) |

**Rule of thumb:** If the type is recursive and the property involves recursion, you need `induction`.

### Structural Induction Example (Trees)

```coq
Inductive tree : Type :=
  | leaf
  | node (val : nat) (lt : tree) (rt : tree).

Theorem insert_is_correct : forall (v : nat) (t : tree),
  element v (insert v t) = true.
Proof.
  intros v t. induction t as [| n l IHl r IHr].
  (* Base: t = leaf   → insert creates node v leaf leaf, element finds v *)
  (* Step: t = node n l r → destruct (leb v n), use IHl or IHr *)
```
- `induction t as [| n l IHl r IHr]` gives **two** IHs: one for the left subtree, one for the right.

### Practice Exercises

1. Prove `mul_0_r : forall n:nat, n * 0 = 0`.
2. Prove `leb_refl : forall n:nat, leb n n = true` — which tactic: simpl, destruct, or induction?
3. Prove `andb_false_r : forall b : bool, andb b false = false` — which tactic?
4. Prove `mult_1_l : forall n:nat, 1 * n = n` — which tactic?
5. Enrich the optimizer `aexp_opt_zero` to also optimize `0 * e → 0` and prove it sound.

---

## Week 3 — Lists, Polymorphism & Higher-Order Functions

### SF Reference
- [Lists.v](file:///wsl.localhost/Ubuntu/home/n_ary/rocq/software_foundations/Soft_foundation_vol1/Lists.v)
- [Poly.v](file:///wsl.localhost/Ubuntu/home/n_ary/rocq/software_foundations/Soft_foundation_vol1/Poly.v)

### Concepts Introduced

1. **`natlist`** — Lists of natural numbers. Cons cells: `nil | cons n l`.
2. **Notations** — `::`, `[]`, `[1;2;3]`, `++`.
3. **List functions** — `repeat`, `length`, `hd`, `tl`, `app`, `rev`.
4. **Proofs about lists** — Induction on list structure: `induction l as [| h t IHt]`.
5. **Polymorphism** — `Inductive list (X:Type)`. Type parameters, `Arguments ... {X}` for implicit args.
6. **Higher-order functions** — `filter`, `map`, `fold` — functions as first-class values.
7. **Anonymous functions** — `fun x => ...`.
8. **Currying** — Multi-arg functions are actually nested single-arg functions.
9. **Maps as functions** — `string → nat` as a data structure, with `empty` and `update`.
10. **Expressions with variables** — Extending `aexp` with `AVar`, evaluation takes a state.

### Key Patterns

#### List Induction
Lists are inductively defined, so proofs follow the same pattern as `nat`:
```coq
induction l as [| h t IHt].
- (* l = [] *)
- (* l = h :: t,  IHt : P(t) *)
```

#### Helper Lemma Pattern
Many list proofs require a helper lemma. Example:
```coq
(* Want to prove: length (rev l) = length l *)
(* Need first: length (l ++ [n]) = S (length l) *)
Theorem length_append_1 : forall (l: natlist) (n:nat),
  length(l ++ [n]) = S(length l).
```
This is a recurring theme: **when a direct proof gets stuck, identify and prove a helper lemma first.**

#### Implicit Arguments & Type Inference
```coq
(* Explicit type passing: *)
Check cons nat 5 (nil nat).

(* With implicit args: *)
Arguments nil {X}.
Arguments cons {X}.
Check cons 5 nil.           (* Rocq infers X = nat *)

(* Or declare inline: *)
Fixpoint repeat'' {X : Type} x count : list X := ...
```

#### Higher-Order Functions
```coq
Fixpoint map {X Y: Type} (f: X -> Y) (l: list X) : list Y :=
  match l with
  | [] => []
  | h :: t => (f h) :: (map f t)
  end.

Compute (map (fun n => n + 1) [1;2;3]).   (* ==> [2; 3; 4] *)
```

### Practice Exercises

1. Prove `app_nil_r : forall l : list X, l ++ [] = l`.
2. Prove `rev_involutive : forall l : list X, rev (rev l) = l`. (Hint: you'll need `rev_app_distr` as helper.)
3. Prove `map_app : forall (f: X→Y) l1 l2, map f (l1 ++ l2) = map f l1 ++ map f l2`.
4. Which of these are well-typed? `d (b a 5)`, `d mumble (b a 5)`, `e bool true`, `e mumble (b c 0)`.
5. Define `flat_map {X Y: Type} (f: X → list Y) (l: list X) : list Y` using `fold`.

---

## Week 4 — The Tactics Toolbox

### SF Reference
- [Tactics.v](file:///wsl.localhost/Ubuntu/home/n_ary/rocq/software_foundations/Soft_foundation_vol1/Tactics.v)

### Concepts Introduced

This week is a **major upgrade** to your proving power. You learn tactics that eliminate common boilerplate patterns.

### Tactic-by-Tactic Breakdown

#### `apply` — Match goal with hypothesis/lemma
```coq
apply H.    (* If goal = conclusion of H, replaces goal with premises of H *)
```
**Before `apply`** you'd do: `rewrite -> H. reflexivity.`  
**With `apply`:** Just `apply H.`

```coq
(* H : n = m -> [n;o] = [m;p] *)
(* Goal: [n;o] = [m;p] *)
apply H.
(* New Goal: n = m *)
```

#### `apply ... with` — Supply hidden variables
```coq
apply trans_eq with (y := [c;d]).
(* Rocq can't infer the intermediate value, so you provide it *)
```

#### `symmetry` — Flip `a = b` to `b = a`
```coq
(* Goal: m = n       H : n = m *)
symmetry. apply H.
(* Also works on hypotheses: symmetry in H2. *)
```

#### `injection` — Extract from injective constructors ⭐
**The power upgrade:** Before W4, proving `S n = S m → n = m` required a manual `assert` with `pred`:
```coq
(* OLD (W1-W3) way: *)
assert (H2: n = pred (S n)). { reflexivity. }
rewrite H2. rewrite H1. simpl. reflexivity.

(* NEW (W4) way: *)
injection H as Hnm. apply Hnm.
```
`injection H as Hnm` extracts `n = m` from `S n = S m` automatically.  
For multiple fields: `injection H as H1 H2.` extracts each pair.

#### `f_equal` — Reduce `f x = f y` to `x = y` ⭐
```coq
(* Goal: S n' = S m' *)
f_equal.
(* New Goal: n' = m' *)
```
**Replaces:** `rewrite H. reflexivity.`

#### `discriminate` — Absurd equations ⭐
If a hypothesis says two different constructors are equal, it's a contradiction:
```coq
(* H : false = true *)
discriminate H.    (* proves anything immediately *)

(* H : S n = O *)
discriminate H.    (* proves anything immediately *)
```
**Principle of explosion:** From falsehood, anything follows.

Also works on hypotheses after `simpl in H`:
```coq
(* H : 0 =? S n' = true *)
simpl in H.        (* H becomes: false = true *)
discriminate H.
```

#### `apply ... in` — Forward reasoning
```coq
(* H1 : n = m -> p = q     H2 : m = n *)
symmetry in H2.    (* H2 : n = m *)
apply H1 in H2.   (* H2 : p = q   ← H2 is REPLACED *)
```
Think: **backward** (`apply H` in goal) vs **forward** (`apply H in H2`).

#### `specialize` — Instantiate a universal
```coq
(* H : forall m, m*n = 0 *)
specialize H with (m := 1).
(* H : 1*n = 0 *)
```

#### `generalize dependent` — Un-introduce a variable ⭐
When you `intros` too early and the induction hypothesis is too weak:
```coq
(* BAD: intros n m H. induction n.  IH: double n' = double m → n' = m  (m is fixed!) *)
(* GOOD: intros n. induction n.     IH: ∀ m, double n' = double m → n' = m *)
```
If you already introduced `m`, use `generalize dependent m` to push it back.

#### `unfold` — Expand definitions
```coq
(* double_plus is defined as n + n, but simpl doesn't expand it *)
unfold double_plus.   (* now goal shows n + n instead of double_plus n *)
```

### Practice Exercises

1. Prove `trans_eq_exercise : forall n m o p, m = (minustwo o) -> (n + p) = m -> (n + p) = (minustwo o)`.
2. Prove `eqb_true : forall n m, n =? m = true -> n = m`. (Hint: `generalize dependent` is needed.)
3. Prove: `forall n m, S n = S m → n = m` both ways — with `assert`+`pred` (old way) and with `injection` (new way).
4. Given `leb n m = true`, prove `(m - n) + n = m`. (This is in the lecture — trace through it.)

---

## Week 5 — Propositions, Logic & Inductively Defined Props

### SF References
- [Logic.v](file:///wsl.localhost/Ubuntu/home/n_ary/rocq/software_foundations/Soft_foundation_vol1/Logic.v)
- [IndProp.v](file:///wsl.localhost/Ubuntu/home/n_ary/rocq/software_foundations/Soft_foundation_vol1/IndProp.v)
- [ProofObjects.v](file:///wsl.localhost/Ubuntu/home/n_ary/rocq/software_foundations/Soft_foundation_vol1/ProofObjects.v)
- [IndPrinciples.v](file:///wsl.localhost/Ubuntu/home/n_ary/rocq/software_foundations/Soft_foundation_vol1/IndPrinciples.v)

### Concepts Introduced

1. **`Prop` type** — Every provable statement has type `Prop`. Propositions are first-class.
2. **Logical connectives:**
   - **Conjunction** `P ∧ Q` — proved with `split`, destructed with `destruct H as [H1 H2]`.
   - **Disjunction** `P ∨ Q` — proved with `left`/`right`, destructed with `destruct H as [H1 | H2]`.
   - **Negation** `¬P` := `P → False`. Uses principle of explosion.
   - **Iff** `P ↔ Q` — a conjunction of two implications.
3. **Existential quantification** — `∃ x, P x`. Proved with `exists witness`.
4. **Inductively defined propositions** — Define propositions with constructors (like data types for proofs).
5. **The `inversion` tactic** — A super-powered `destruct` for inductive props.
6. **Curry-Howard correspondence** — Propositions ≅ types, proofs ≅ programs.

### Tactic Details

#### `split` — Prove a conjunction
```coq
(* Goal: n = 0 ∧ m = 0 *)
split.
(* Subgoal 1: n = 0 *)
(* Subgoal 2: m = 0 *)
```

#### `left` / `right` — Prove a disjunction
```coq
(* Goal: n = 0 ∨ n = S (pred n) *)
(* When n = 0: *)  left. reflexivity.
(* When n = S n': *)  right. reflexivity.
```

#### Destructing conjunctions and disjunctions in hypotheses
```coq
(* Conjunction: H : P ∧ Q *)
destruct H as [HP HQ].    (* gives HP : P  and  HQ : Q *)

(* Disjunction: H : P ∨ Q *)
destruct H as [HP | HQ].  (* two sub-goals: one with HP, one with HQ *)
```

#### Negation pattern
```coq
(* ¬P is defined as P → False *)
unfold not.               (* reveals the P → False definition *)
intros H.                 (* assume P *)
(* ... derive False, often using discriminate or applying another negation *)
```

#### `exfalso` — Change goal to `False`
```coq
(* Goal: b = false      H : b ≠ true *)
exfalso. apply H. reflexivity.
```

#### `exists` — Provide a witness
```coq
(* Goal: ∃ n, 4 = double n *)
exists 2. reflexivity.
```

#### `inversion` — The power tactic ⭐⭐
This is the **biggest upgrade** in W5. It replaces the combo of `destruct` + `injection` + `discriminate` for inductive propositions.

```coq
(* H : ev (S (S n)) *)
inversion H as [| n' E' Hnn'].
(* Automatically figures out that only ev_SS could build this, giving E' : ev n *)
```

**Before `inversion`** (manual way):
```coq
apply ev_inversion in H. destruct H as [H1 | H2].
- discriminate.
- destruct H2 as [n' [H21 H22]]. injection H21 as H21'. rewrite H21'. apply H22.
```

**After `inversion`:**
```coq
inversion H as [| n' E' Hnn']. apply E'.
```

One line vs five!

### Curry-Howard Correspondence

| Logic | Programming |
|---|---|
| Proposition `P` | Type `P` |
| Proof of `P` | Value of type `P` |
| `P → Q` | Function type `P → Q` |
| `P ∧ Q` | Product type `P × Q` |
| `P ∨ Q` | Sum type `P + Q` |
| `∀ x, P x` | Dependent function `Π x, P x` |
| `∃ x, P x` | Dependent pair `Σ x, P x` |

Proofs can be written directly as terms:
```coq
Definition ev_4' : ev 4 := ev_SS 2 (ev_SS 0 ev_0).

(* Equivalent to: *)
Theorem ev_4 : ev 4.
Proof. apply ev_SS. apply ev_SS. apply ev_0. Qed.
```

### Inductively Defined Propositions — `ev` example
```coq
Inductive ev : nat -> Prop :=
| ev_0 : ev 0
| ev_SS (n : nat) (H : ev n) : ev (S (S n)).
```
- `ev_0` is a proof that 0 is even.
- `ev_SS` says: given a proof that `n` is even, we can construct a proof that `S (S n)` is even.

### Practice Exercises

1. Prove `or_distributes_over_and : ∀ P Q R, P ∨ (Q ∧ R) ↔ (P ∨ Q) ∧ (P ∨ R)`.
2. Prove `ev_sum : ∀ n m, ev n → ev m → ev (n + m)`.
3. Prove `¬(ev 1)` using `inversion`.
4. Define `Odd n := ∃ m, n = S (double m)` and prove `Even_Odd_next : ∀ n, Even n → Odd (S n)`.
5. Prove `le_antisym : ∀ n m, n ≤ m → m ≤ n → n = m`. (Uses the [le](file://wsl.localhost/Ubuntu/home/n_ary/rocq/software_foundations/Soft_foundation_vol1/Makefile) inductive prop from the lecture.)

---

## Week 6 — IMP: Imperative Language Semantics

### SF Reference
- [Imp.v](file:///wsl.localhost/Ubuntu/home/n_ary/rocq/software_foundations/Soft_foundation_vol1/Imp.v)

### Concepts Introduced

1. **IMP syntax** — A small imperative language with `skip`, assignment, sequencing, `if-then-else`, `while`.
2. **Total maps** — `string → X` with `empty` and `update`, used as program states.
3. **Coercions & custom notations** — `Coercion AId : string >-> aexp`, `<{ ... }>` parser.
4. **Evaluation as functions** — `aeval`, `beval` work for deterministic expressions.
5. **Why `Fixpoint` fails for commands** — While loops may not terminate, so Rocq rejects a recursive evaluator.
6. **Evaluation as inductive relations** — `cevalR` defines big-step operational semantics.
7. **Determinism** — Proving that evaluation is deterministic.
8. **Tacticals** — `;` (semicolon), `try`, `subst`, `constructor`, `assumption`.
9. **`remember`** — Preserves structure of terms during induction.

### Syntax in Coq
```coq
Inductive com : Type :=
  | CSkip
  | CAsgn (x : string) (a : aexp)
  | CSeq (c1 c2 : com)
  | CIf (b : bexp) (c1 c2 : com)
  | CWhile (b : bexp) (c : com).
```

With notation: `<{ X := 5; Y := X + 1 }>`

### Big-Step Semantics (as inductive relation)
```coq
Inductive cevalR : state -> com -> state -> Prop :=
| E_Skip st : st =[skip]=>c st
| E_Asgn st X a n (Ha: aeval st a = n) :
    st =[X := a]=>c (X !-> n; st)
| E_Seq st st' st'' c1 c2
    (Hc1: st =[c1]=>c st'') (Hc2: st'' =[c2]=>c st') :
    st =[c1; c2]=>c st'
| E_IfTrue / E_IfFalse ...
| E_WhileFalse / E_WhileTrue ...
```

Each rule is a **constructor** — a proof that a certain evaluation happened.

### New Tactics / Concepts

#### `subst` — Automatic rewriting ⭐
```coq
(* If context has H : x = expr *)
subst.   (* replaces x with expr everywhere and removes H *)
```
**Replaces** many manual `rewrite` calls in one shot.

#### `constructor` — Auto-apply inductive constructors
```coq
(* Goal: st =[skip]=>c st *)
constructor.   (* Rocq finds that E_Skip matches *)
```
**Replaces** explicit `apply E_Skip`, `apply E_Asgn` etc.

#### `;` (semicolon tactical)
```coq
(* OLD: *)
intros H; induction H.
- reflexivity. - reflexivity. - simpl. subst. reflexivity.
  - simpl. subst. reflexivity. - simpl. subst. reflexivity.

(* NEW: *)
intros H; induction H; simpl; subst; reflexivity.
```
The `;` applies the next tactic to **all** subgoals. Combine with `try` for robustness.

#### `try` — Attempt without failing
```coq
constructor; try apply IHa1; try apply IHa2; reflexivity.
(* try ensures that if apply IHa1 fails on some subgoal, it just skips *)
```

#### `remember` — Pin down a term
Used when inducting over a hypothesis whose arguments are not simple variables:
```coq
remember <{ while true do skip end }> as loopdef eqn:Heqloopdef.
induction contra; try (discriminate Heqloopdef).
```

### Proof Walkthrough: Determinism of IMP

This is the capstone proof of W6:

```coq
Theorem cevalR_deterministic: forall c st st1 st2,
     st =[ c ]=>c st1 ->  st =[ c ]=>c st2 ->  st1 = st2.
```

**Strategy:** Induction on the first evaluation derivation `E1`, then inversion on `E2` to match cases.

Key proof steps:
- **Skip case:** `inversion E2. reflexivity.` — only `E_Skip` applies.
- **Assignment case:** `inversion E2. subst. reflexivity.` — both evaluate `a` to same `n`.
- **Sequence case:** `inversion E2. apply IHE1_1 in Hc1.` — chain IHs together.
- **If-true vs if-false:** `rewrite HTrue in HFalse. discriminate.` — contradictory guard values.
- **While-true:** Needs `apply IHE1_1 in Hc` then `apply IHE1_2 in Hr`.

### Non-termination: Loop never stops
```coq
Theorem loop_never_stops : forall st st', ~(st =[ loop ]=>c st').
Proof.
  intros st st' contra. unfold loop in contra.
  remember <{ while true do skip end }> as loopdef.
  induction contra; try (discriminate Heqloopdef).
  - injection Heqloopdef as Hb Hc. subst. discriminate HFalse.
  - apply IHcontra2. apply Heqloopdef.
Qed.
```

### Practice Exercises

1. Prove `cevalR_example1` yourself: `initial_state =[c1]=>c (Y !-> 1; Z !-> 5; X !-> 5)`.
2. Write an IMP program that computes `2^X` and store result in `Y`. (Define the AST, don't need to prove it.)
3. Prove `XtimesYinZ_spec` yourself — the result of `Z := X * Y`.
4. Prove `no_whiles_terminating` — every while-free program terminates.
5. **Challenge:** Prove that `<{ X := 1; while X <= 10 do X := X + 1 end }>` terminates (this requires finding the right final state and building the derivation tree).

---

## Summary: The Tactic Evolution

```mermaid
graph LR
    A["W1: simpl, reflexivity,<br/>rewrite, destruct"] --> B["W2: induction, assert,<br/>replace"]
    B --> C["W3: Same tactics,<br/>applied to lists & polymorphism"]
    C --> D["W4: apply, injection,<br/>f_equal, discriminate,<br/>specialize, unfold"]
    D --> E["W5: split, left/right,<br/>exists, inversion,<br/>exfalso"]
    E --> F["W6: subst, constructor,<br/>; try, assumption,<br/>remember"]
```

**Key evolution points:**
- **W2** (`induction`): Unlocks proofs about all recursive types. Without it, you can't prove `n + 0 = n`.
- **W4** (`injection` + `discriminate`): Eliminates tedious manual constructor reasoning. `apply` replaces `rewrite`+`reflexivity` patterns.
- **W5** (`inversion`): Subsumes `destruct`+`injection`+`discriminate` in one tactic for inductive propositions.
- **W6** (`;` + `try` + `subst` + `constructor`): Turns 10-line repetitive proofs into 1-2 lines. `subst` replaces chains of `rewrite`.
