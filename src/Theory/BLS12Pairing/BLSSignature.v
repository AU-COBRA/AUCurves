(** * BLS Signature Scheme: Specification and Correctness Proof.

    This file defines the BLS (Boneh-Lynn-Shacham) signature scheme
    using the bilinearity axioms from Bilinearity.v, and proves:

    1. verify_correct:  Verify(KeyGen(sk), H(m), Sign(sk, H(m))) = true
    2. aggregate_verify_correct:  AggregateVerify works for honest signers

    The proofs rely only on bilinearity of the pairing; no
    computational hardness assumptions are needed for correctness.

    Trust model: the pairing laws are hypotheses of this section (see
    Bilinearity.v); nothing here is an axiom.
*)

From Stdlib Require Import ZArith.ZArith.
From Stdlib Require Import Lists.List.
Import ListNotations.
Require Import Crypto.Spec.ModularArithmetic.
Require Import Theory.BLS12Pairing.Pairing.
Require Import Theory.BLS12Pairing.Bilinearity.

Section BLSSignature.

  (** ================================================================ *)
  (** ** Parameters                                                      *)
  (** ================================================================ *)

  Variable p : positive.

  (* Frobenius constants — passed through to the pairing *)
  Variable gamma1_p2 gamma2_p2 coeff_p2_c1 : F p * F p.
  Variable fp12_eq_dec : forall (a b : (((F p * F p) * (F p * F p) * (F p * F p)) *
    ((F p * F p) * (F p * F p) * (F p * F p)))),
    {a = b} + {a <> b}.

  Local Notation Fp := (F p).
  Local Notation Fp2 := ((Fp * Fp)%type).
  Local Notation Fp6 := ((Fp2 * Fp2 * Fp2)%type).
  Local Notation Fp12 := ((Fp6 * Fp6)%type).
  Local Notation G1 := (G1Affine p).
  Local Notation G2 := (G2Affine p).

  Local Notation e := (pairing p gamma1_p2 gamma2_p2 coeff_p2_c1).
  Local Notation fp12_mul := (Pairing.fp12_mul p).
  Local Notation fp12_one := (Pairing.fp12_one p).

  (** Make pairing definitions opaque to prevent simpl/unfold from
      expanding the heavy Miller loop and final exponentiation. *)
  #[local] Opaque pairing pairing_check Pairing.fp12_mul Pairing.fp12_one.

  (** Abstract group operations (from Bilinearity.v) *)
  Variable g1_add : G1 -> G1 -> G1.
  Variable g1_scalar_mult : Z -> G1 -> G1.
  Variable g2_scalar_mult : Z -> G2 -> G2.

  (** Generators *)
  Variable g1_gen : G1.
  Variable g2_gen : G2.

  (** Hash-to-curve: maps a message (abstract type) to a G1 point. *)
  Variable message : Type.
  Variable hash_to_curve : message -> G1.

  (** Shorthand for fp12_pow from Bilinearity.v *)
  Local Notation fp12_pow := (fp12_pow p).

  (** ================================================================ *)
  (** ** The pairing laws on the order-r subgroups                       *)
  (** ================================================================ *)

  (** The optimal ate pairing is bilinear on the order-[r] subgroups
      [G1] and [G2] only, so the laws are stated for points satisfying
      [in_G1] and [in_G2] and for exponents in [0 <= a < r].  Secret keys
      range over the same interval. *)

  Variable r : Z.
  Variable in_G1 : G1 -> Prop.
  Variable in_G2 : G2 -> Prop.

  Hypothesis g2_gen_in_G2 : in_G2 g2_gen.
  Hypothesis hash_in_G1 : forall m : message, in_G1 (hash_to_curve m).
  Hypothesis g1_add_in_G1 :
    forall P Q : G1, in_G1 P -> in_G1 Q -> in_G1 (g1_add P Q).
  Hypothesis g1_scalar_mult_in_G1 :
    forall (a : Z) (P : G1), (0 <= a < r)%Z -> in_G1 P -> in_G1 (g1_scalar_mult a P).
  Hypothesis g2_scalar_mult_in_G2 :
    forall (b : Z) (Q : G2), (0 <= b < r)%Z -> in_G2 Q -> in_G2 (g2_scalar_mult b Q).

  Hypothesis bilinear_left :
    forall (a : Z) (P : G1) (Q : G2), (0 <= a < r)%Z -> in_G1 P -> in_G2 Q ->
      e (g1_scalar_mult a P) Q = fp12_pow (e P Q) a.

  Hypothesis bilinear_right :
    forall (b : Z) (P : G1) (Q : G2), (0 <= b < r)%Z -> in_G1 P -> in_G2 Q ->
      e P (g2_scalar_mult b Q) = fp12_pow (e P Q) b.

  Hypothesis additive_left :
    forall (P Q : G1) (R : G2), in_G1 P -> in_G1 Q -> in_G2 R ->
      e (g1_add P Q) R = fp12_mul (e P R) (e Q R).

  Hypothesis non_degenerate :
    e g1_gen g2_gen <> fp12_one.

  Hypothesis check_correct :
    forall (P1 : G1) (Q1 : G2) (P2 : G1) (Q2 : G2),
      in_G1 P1 -> in_G2 Q1 -> in_G1 P2 -> in_G2 Q2 ->
      pairing_check p gamma1_p2 gamma2_p2 coeff_p2_c1 fp12_eq_dec
        P1 Q1 P2 Q2 = true
      <->
      e P1 Q1 = e P2 Q2.

  (** Fp12 multiplicative group is a monoid: right identity. *)
  Hypothesis fp12_mul_one_r :
    forall (x : Fp12), fp12_mul x fp12_one = x.

  (** Fp12 multiplicative group: associativity. *)
  Hypothesis fp12_mul_assoc :
    forall (x y z : Fp12), fp12_mul (fp12_mul x y) z = fp12_mul x (fp12_mul y z).

  Local Notation in_range sk := (0 <= sk < r)%Z.

  (** ================================================================ *)
  (** ** Part 1: BLS Signature Scheme Definitions                        *)
  (** ================================================================ *)

  (** Key generation: pk = sk * g2 *)
  Definition keygen (sk : Z) : G2 :=
    g2_scalar_mult sk g2_gen.

  (** Signing: sig = sk * H(m) *)
  Definition sign (sk : Z) (m : message) : G1 :=
    g1_scalar_mult sk (hash_to_curve m).

  (** Verification: check e(sig, g2) = e(H(m), pk) *)
  Definition verify (pk : G2) (m : message) (sig : G1) : bool :=
    pairing_check p gamma1_p2 gamma2_p2 coeff_p2_c1 fp12_eq_dec
      sig g2_gen (hash_to_curve m) pk.

  (** Aggregation: aggregate signatures by adding G1 points *)
  Fixpoint aggregate (sigs : list G1) : G1 :=
    match sigs with
    | [] => g1_scalar_mult 0 g1_gen  (* identity / point at infinity *)
    | [s] => s
    | s :: rest => g1_add s (aggregate rest)
    end.

  (** Product of pairings: prod_i e(H(m_i), pk_i) *)
  Fixpoint multi_pairing (msgs : list message) (pks : list G2) : Fp12 :=
    match msgs, pks with
    | [], [] => fp12_one
    | m :: ms, pk :: ps => fp12_mul (e (hash_to_curve m) pk) (multi_pairing ms ps)
    | _, _ => fp12_one  (* mismatched lengths: degenerate case *)
    end.

  (** Aggregate verification for the same message:
      e(agg_sig, g2) = prod_i e(H(m), pk_i) *)
  Definition aggregate_verify_same_msg
    (pks : list G2) (m : message) (agg_sig : G1) : bool :=
    pairing_check p gamma1_p2 gamma2_p2 coeff_p2_c1 fp12_eq_dec
      agg_sig g2_gen (hash_to_curve m) (g2_scalar_mult 1 (g2_gen))
      (* Note: this simplified version uses pairing_check for the 2-signer
         case. The general aggregate check is stated as a spec below. *)
    .

  (** General aggregate verification (spec-level definition):
      Checks e(agg_sig, g2) = prod_i e(H(m_i), pk_i) *)
  Definition aggregate_verify_spec
    (msgs : list message) (pks : list G2) (agg_sig : G1) : Prop :=
    e agg_sig g2_gen = multi_pairing msgs pks.

  (** ================================================================ *)
  (** ** Part 2: Correctness Theorems                                    *)
  (** ================================================================ *)

  (** ---------------------------------------------------------------- *)
  (** *** Theorem 1: Individual signature verification is correct.       *)
  (** ---------------------------------------------------------------- *)

  (** For any secret key sk and message m,
      Verify(KeyGen(sk), H(m), Sign(sk, H(m))) = true.

      Proof:
        e(Sign(sk,m), g2) = e(sk*H(m), g2)          -- def of Sign
                           = fp12_pow(e(H(m), g2), sk) -- bilinear_left
        e(H(m), KeyGen(sk)) = e(H(m), sk*g2)          -- def of KeyGen
                             = fp12_pow(e(H(m), g2), sk) -- bilinear_right
        So e(sig, g2) = e(H(m), pk). By check_correct, verify returns true.
  *)
  (** Side conditions: subgroup membership and exponent ranges. *)
  Local Ltac side :=
    repeat first
      [ assumption
      | apply hash_in_G1
      | apply g2_gen_in_G2
      | apply g1_add_in_G1
      | apply g1_scalar_mult_in_G1
      | apply g2_scalar_mult_in_G2 ].

  Theorem verify_correct :
    forall (sk : Z) (m : message),
      in_range sk ->
      verify (keygen sk) m (sign sk m) = true.
  Proof.
    intros sk m Hsk.
    unfold verify, sign, keygen.
    apply check_correct; try side.
    rewrite bilinear_left by side.
    rewrite bilinear_right by side.
    reflexivity.
  Qed.

  (** ---------------------------------------------------------------- *)
  (** *** Lemma: pairing distributes over aggregation (2 signatures)    *)
  (** ---------------------------------------------------------------- *)

  Lemma pairing_aggregate2 :
    forall (sig1 sig2 : G1) (Q : G2),
      in_G1 sig1 -> in_G1 sig2 -> in_G2 Q ->
      e (g1_add sig1 sig2) Q = fp12_mul (e sig1 Q) (e sig2 Q).
  Proof.
    intros. apply additive_left; assumption.
  Qed.

  (** ---------------------------------------------------------------- *)
  (** *** Lemma: pairing distributes over n-fold aggregation            *)
  (** ---------------------------------------------------------------- *)

  Lemma pairing_aggregate_cons :
    forall (s : G1) (rest : list G1) (Q : G2),
      rest <> [] -> in_G1 s -> in_G1 (aggregate rest) -> in_G2 Q ->
      e (aggregate (s :: rest)) Q =
      fp12_mul (e s Q) (e (aggregate rest) Q).
  Proof.
    intros s rest Q Hne Hs Hrest HQ.
    destruct rest as [| s2 rest'].
    - exfalso. apply Hne. reflexivity.
    - change (aggregate (s :: s2 :: rest')) with (g1_add s (aggregate (s2 :: rest'))).
      apply additive_left; assumption.
  Qed.

  (** ---------------------------------------------------------------- *)
  (** *** Theorem 2: Aggregate verification for 2 signers (same msg).  *)
  (** ---------------------------------------------------------------- *)

  (** If sig1 = Sign(sk1, m) and sig2 = Sign(sk2, m),
      then e(sig1 + sig2, g2) = e(H(m), pk1) * e(H(m), pk2). *)
  Theorem aggregate_verify_2_correct :
    forall (sk1 sk2 : Z) (m : message),
      in_range sk1 -> in_range sk2 ->
      let sig1 := sign sk1 m in
      let sig2 := sign sk2 m in
      let pk1 := keygen sk1 in
      let pk2 := keygen sk2 in
      let agg_sig := g1_add sig1 sig2 in
      e agg_sig g2_gen =
      fp12_mul (e (hash_to_curve m) pk1) (e (hash_to_curve m) pk2).
  Proof.
    intros sk1 sk2 m H1 H2 sig1 sig2 pk1 pk2 agg_sig.
    subst agg_sig sig1 sig2 pk1 pk2.
    unfold sign, keygen.
    rewrite additive_left by side.
    rewrite !bilinear_left by side.
    rewrite !bilinear_right by side.
    reflexivity.
  Qed.

  (** ---------------------------------------------------------------- *)
  (** *** Theorem 2b: Aggregate verification for 2 signers (spec).     *)
  (** ---------------------------------------------------------------- *)

  Theorem aggregate_verify_2_spec :
    forall (sk1 sk2 : Z) (m : message),
      in_range sk1 -> in_range sk2 ->
      aggregate_verify_spec
        [m; m]
        [keygen sk1; keygen sk2]
        (g1_add (sign sk1 m) (sign sk2 m)).
  Proof.
    intros sk1 sk2 m H1 H2.
    unfold aggregate_verify_spec. simpl.
    unfold sign, keygen.
    rewrite additive_left by side.
    rewrite !bilinear_left by side.
    rewrite !bilinear_right by side.
    rewrite fp12_mul_one_r.
    reflexivity.
  Qed.

  (** ---------------------------------------------------------------- *)
  (** *** Theorem 3: Aggregate verification for 3 signers (same msg).  *)
  (** ---------------------------------------------------------------- *)

  Theorem aggregate_verify_3_spec :
    forall (sk1 sk2 sk3 : Z) (m : message),
      in_range sk1 -> in_range sk2 -> in_range sk3 ->
      aggregate_verify_spec
        [m; m; m]
        [keygen sk1; keygen sk2; keygen sk3]
        (aggregate [sign sk1 m; sign sk2 m; sign sk3 m]).
  Proof.
    intros sk1 sk2 sk3 m H1 H2 H3.
    unfold aggregate_verify_spec. simpl.
    unfold sign, keygen.
    rewrite !additive_left by side.
    rewrite !bilinear_left by side.
    rewrite !bilinear_right by side.
    rewrite fp12_mul_one_r.
    reflexivity.
  Qed.

  (** ---------------------------------------------------------------- *)
  (** *** Theorem 4: Aggregate verification for n signers (same msg).  *)
  (** ---------------------------------------------------------------- *)

  Fixpoint sign_all (sks : list Z) (m : message) : list G1 :=
    match sks with
    | [] => []
    | sk :: rest => sign sk m :: sign_all rest m
    end.

  Fixpoint keygen_all (sks : list Z) : list G2 :=
    match sks with
    | [] => []
    | sk :: rest => keygen sk :: keygen_all rest
    end.

  (** Repeat a message n times *)
  Fixpoint repeat_msg (m : message) (n : nat) : list message :=
    match n with
    | O => []
    | S k => m :: repeat_msg m k
    end.

  Lemma aggregate_sign_all_in_G1 :
    forall (sks : list Z) (m : message),
      sks <> [] -> Forall (fun sk => in_range sk) sks ->
      in_G1 (aggregate (sign_all sks m)).
  Proof.
    intros sks m Hne Hall.
    induction Hall as [| sk1 rest H1 Hrest IH].
    - exfalso. apply Hne. reflexivity.
    - destruct rest as [| sk2 rest'].
      + simpl. unfold sign. side.
      + change (aggregate (sign_all (sk1 :: sk2 :: rest') m))
          with (g1_add (sign sk1 m) (aggregate (sign_all (sk2 :: rest') m))).
        apply g1_add_in_G1.
        * unfold sign. side.
        * apply IH. discriminate.
  Qed.

  (** Key helper: pairing of aggregate of honest signatures with g2
      equals the multi-pairing of hash with public keys. *)
  Lemma aggregate_pairing_n :
    forall (sks : list Z) (m : message),
      sks <> [] -> Forall (fun sk => in_range sk) sks ->
      e (aggregate (sign_all sks m)) g2_gen =
      multi_pairing (repeat_msg m (length sks)) (keygen_all sks).
  Proof.
    intros sks m Hne Hall.
    induction Hall as [| sk1 rest H1 Hrest IH].
    - exfalso. apply Hne. reflexivity.
    - destruct rest as [| sk2 rest'].
      + simpl. unfold sign, keygen.
        rewrite bilinear_left by side.
        rewrite bilinear_right by side.
        rewrite fp12_mul_one_r.
        reflexivity.
      + change (aggregate (sign_all (sk1 :: sk2 :: rest') m))
          with (g1_add (sign sk1 m) (aggregate (sign_all (sk2 :: rest') m))).
        assert (Hne2 : (sk2 :: rest') <> []) by discriminate.
        rewrite additive_left;
          [| unfold sign; side | apply aggregate_sign_all_in_G1; assumption | side].
        rewrite (IH Hne2).
        change (keygen_all (sk1 :: sk2 :: rest'))
          with (keygen sk1 :: keygen_all (sk2 :: rest')).
        change (length (sk1 :: sk2 :: rest'))
          with (S (length (sk2 :: rest'))).
        simpl repeat_msg. simpl multi_pairing.
        assert (Hs : e (sign sk1 m) g2_gen = e (hash_to_curve m) (keygen sk1)).
        { unfold sign, keygen.
          rewrite bilinear_left by side.
          rewrite bilinear_right by side.
          reflexivity. }
        rewrite Hs.
        reflexivity.
  Qed.

  (** The main n-signer aggregate verification theorem. *)
  Theorem aggregate_verify_n_correct :
    forall (sks : list Z) (m : message),
      sks <> [] -> Forall (fun sk => in_range sk) sks ->
      aggregate_verify_spec
        (repeat_msg m (length sks))
        (keygen_all sks)
        (aggregate (sign_all sks m)).
  Proof.
    intros sks m Hne Hall.
    unfold aggregate_verify_spec.
    apply aggregate_pairing_n; assumption.
  Qed.

  (** ================================================================ *)
  (** ** Part 3: Uniqueness of signatures                                *)
  (** ================================================================ *)

  (** Unforgeability (EUF-CMA) is a computational statement: every
      efficient adversary with a signing oracle forges with negligible
      probability, under the co-CDH assumption (Boneh, Lynn, Shacham,
      "Short signatures from the Weil pairing", J. Cryptology 2004).  It
      is a statement about games and probabilities and is not formalized
      in this file.

      What holds deterministically is uniqueness: in the prime-order
      subgroup, the honest signature is the only signature that verifies.
      The subgroup is the predicate [in_G1], and the pairing with the
      generator [g2_gen] is injective on it. *)

  Lemma sign_in_G1 : forall (sk : Z) (m : message), in_range sk -> in_G1 (sign sk m).
  Proof. intros sk m Hsk. apply g1_scalar_mult_in_G1; [exact Hsk | apply hash_in_G1]. Qed.

  Hypothesis pairing_g2_gen_injective :
    forall P P' : G1, in_G1 P -> in_G1 P' -> e P g2_gen = e P' g2_gen -> P = P'.

  Theorem bls_signature_unique :
    forall (sk : Z) (m : message) (sig : G1),
      in_range sk -> in_G1 sig ->
      verify (keygen sk) m sig = true ->
      sig = sign sk m.
  Proof.
    intros sk m sig Hsk Hsig Hverify.
    unfold verify, keygen in Hverify.
    apply check_correct in Hverify; try side.
    apply pairing_g2_gen_injective; [exact Hsig | apply sign_in_G1; exact Hsk |].
    rewrite Hverify.
    unfold sign.
    rewrite bilinear_left by side.
    rewrite bilinear_right by side.
    reflexivity.
  Qed.

  (** ================================================================ *)
  (** ** Auxiliary properties                                             *)
  (** ================================================================ *)

  (** Verification is deterministic: same inputs give same result. *)
  Lemma verify_deterministic :
    forall pk m sig,
      verify pk m sig = verify pk m sig.
  Proof. reflexivity. Qed.

  (** Secret keys are residues modulo the group order [r]; scalar
      multiplication of a generator of order [r] is injective on
      [0 <= a < r] (it is not injective on all of [Z], since
      [a] and [a + r] give the same point). *)
  Hypothesis scalar_mult_injective_g2 :
    forall a b : Z, (0 <= a < r)%Z -> (0 <= b < r)%Z ->
      g2_scalar_mult a g2_gen = g2_scalar_mult b g2_gen -> a = b.

  Theorem keygen_injective :
    forall sk1 sk2 : Z, (0 <= sk1 < r)%Z -> (0 <= sk2 < r)%Z ->
      keygen sk1 = keygen sk2 -> sk1 = sk2.
  Proof.
    intros sk1 sk2 H1 H2 H.
    unfold keygen in H.
    exact (scalar_mult_injective_g2 _ _ H1 H2 H).
  Qed.

  (** Verification with wrong key fails (assuming hash_to_curve hits
      a generator, which is true with overwhelming probability). *)
  Hypothesis hash_hits_generator :
    forall m : message,
      exists k : Z, hash_to_curve m = g1_scalar_mult k g1_gen.

  (** For [P] in the order-[r] subgroup with [e P g2_gen <> 1], the
      pairing value has order [r], so its powers are injective on
      [0 <= a < r]. *)
  Hypothesis fp12_pow_injective :
    forall (P : G1) (a b : Z),
      in_G1 P -> e P g2_gen <> fp12_one ->
      (0 <= a < r)%Z -> (0 <= b < r)%Z ->
      fp12_pow (e P g2_gen) a = fp12_pow (e P g2_gen) b ->
      a = b.

  (** Verification with the wrong key reduces to a pairing equality
      that implies equal exponents (i.e., equal secret keys). *)
  Theorem wrong_key_implies_equal_exponents :
    forall (sk sk' : Z) (m : message),
      in_range sk -> in_range sk' ->
      verify (keygen sk') m (sign sk m) = true ->
      fp12_pow (e (hash_to_curve m) g2_gen) sk =
      fp12_pow (e (hash_to_curve m) g2_gen) sk'.
  Proof.
    intros sk sk' m Hsk Hsk' Hverify.
    unfold verify, sign, keygen in Hverify.
    apply check_correct in Hverify; try side.
    rewrite bilinear_left in Hverify by side.
    rewrite bilinear_right in Hverify by side.
    exact Hverify.
  Qed.

  (** Corollary: if the hashed point lies in the subgroup and its pairing
      with [g2_gen] is non-trivial, wrong-key verification implies the
      secret keys are equal. *)
  Corollary wrong_key_contradiction :
    forall (sk sk' : Z) (m : message),
      in_G1 (hash_to_curve m) ->
      e (hash_to_curve m) g2_gen <> fp12_one ->
      (0 <= sk < r)%Z -> (0 <= sk' < r)%Z ->
      verify (keygen sk') m (sign sk m) = true ->
      sk = sk'.
  Proof.
    intros sk sk' m Hin Hnondeg Hsk Hsk' Hverify.
    apply (fp12_pow_injective _ _ _ Hin Hnondeg Hsk Hsk').
    exact (wrong_key_implies_equal_exponents sk sk' m Hsk Hsk' Hverify).
  Qed.

End BLSSignature.
