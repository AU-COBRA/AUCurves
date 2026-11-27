(** * PairingSpec: the complete optimal-ate pairing as a Gallina function.

    Combines:
      1. The affine Miller loop from [Affine.v]
      2. Frobenius corrections for BN curves (from [CurveParams.optimal_ate_extras])
      3. Final exponentiation (easy part + hard part)

    The resulting [optimal_ate] function is the SPEC that the bedrock2
    pairing implementations must equal. It is parametric over:
      - [CurveParams] (the trusted curve data)
      - [FieldOps] (the tower operations)
      - [TowerOps] (additional operations needed beyond FieldOps: frobenius, conjugate, inv)

    Bilinearity of the BLS12-381 instance is proved in the Commitments
    development, which depends on this one, through the Tate pairing.

    The key design principle: every constant, every formula, every
    correction step is DERIVED from [CurveParams], not hardcoded. A
    wrong Frobenius constant or a missing Q1/Q2 correction makes the
    spec compute a different value, so the equivalence proof against
    bedrock2 fails at [Qed] time.
*)

From Stdlib Require Import ZArith.ZArith.
From Stdlib Require Import Lists.List. Import ListNotations.
From Stdlib Require Import Bool.Bool.

Require Import Bedrock.Field.PairingTheory.Affine.
Require Import Bedrock.Field.PairingTheory.CurveParams.

Local Open Scope Z_scope.

(** The definitions of the pairing recipe (Section [PairingSpec]: [frobenius_Q],
    [frobenius2_Q], [apply_correction(s)], [final_exp_easy], [final_exp_hard], [final_exp],
    [optimal_ate]) are in [PairingSpecDefs.v], re-exported here. *)
Require Export Bedrock.Field.PairingTheory.PairingSpecDefs.
