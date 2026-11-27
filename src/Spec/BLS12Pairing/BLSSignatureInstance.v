(** * BLS Signature Instance: Concrete BLS12-381 with hash-to-curve.

    Instantiates the abstract BLS signature scheme (BLSSignature.v)
    with:
    - The BLS12-381 prime and optimal Ate pairing (Pairing.v)
    - Concrete hash-to-curve from RFC 9380 (HashToCurve.v)
    - Bilinearity axioms from Bilinearity.v

    Result: an executable BLS signature scheme over BLS12-381 where
    sign/verify/aggregate are Gallina functions that compute on
    concrete byte-string messages.

    Trust model:
    - The pairing laws (bilinearity, non-degeneracy, [pairing_check]
      correctness) and two Fp12 monoid laws are hypotheses of the
      correctness theorems, not axioms: as axioms over all points and
      all exponents they are false (see [Bilinearity.v]).
    - SHA-256 axiom (HashToCurve.v uses SHA-256 XMD)
    - co-CDH for unforgeability (standard)
*)

From Stdlib Require Import ZArith BinPos List Bool.
Import ListNotations.
Require Import Crypto.Spec.ModularArithmetic.
Require Import Theory.BLS12Pairing.Pairing.
Require Import Theory.BLS12Pairing.Bilinearity.
Require Import Theory.BLS12Pairing.BLSSignature.
Require Import Spec.HashToCurve.
Require Spec.HashToCurveG2.
Require Theory.BLS12Pairing.Frob381.
Require Stdlib.Strings.String.

Local Notation byte := Byte.byte.

Local Open Scope Z_scope.

(* ================================================================== *)
(** * BLS12-381 prime (shared with HashToCurve.v)                      *)
(* ================================================================== *)

(** The prime from HashToCurve.v *)
Definition bls12_p_pos : positive := HashToCurve.p_pos.

Local Notation Fp := (F bls12_p_pos).
Local Notation Fp2 := ((Fp * Fp)%type).
Local Notation Fp6 := ((Fp2 * Fp2 * Fp2)%type).
Local Notation Fp12 := ((Fp6 * Fp6)%type).
Local Notation G1 := (G1Affine bls12_p_pos).
Local Notation G2 := (G2Affine bls12_p_pos).

(* ================================================================== *)
(** * Bridge: HashToCurve affine_point -> Pairing.G1Affine             *)
(* ================================================================== *)

(** Convert HashToCurve's option-based affine point to Pairing's
    record-based G1Affine. *)
Definition affine_to_G1 (pt : HashToCurve.affine_point) : G1 :=
  match pt with
  | Some (x, y) => mk_g1_affine bls12_p_pos x y false
  | None => mk_g1_affine bls12_p_pos (@F.zero bls12_p_pos) (@F.zero bls12_p_pos) true
  end.

(* ================================================================== *)
(** * Concrete hash-to-curve as G1-valued function                     *)
(* ================================================================== *)

(** Domain separation tag of the basic BLS signature scheme with
    signatures in G1 (draft-irtf-cfrg-bls-signature, section 4.2.1). *)
Module BlsDst.
  Import Stdlib.Strings.String.
  Definition dst : list byte :=
    list_byte_of_string "BLS_SIG_BLS12381G1_XMD:SHA-256_SSWU_RO_NUL_"%string.
End BlsDst.
Definition bls_dst : list byte := BlsDst.dst.

(** Concrete hash-to-curve: message bytes -> G1 point. *)
Definition bls12_hash_to_curve (msg : list byte) : G1 :=
  affine_to_G1 (HashToCurve.hash_to_curve msg bls_dst).

(* ================================================================== *)
(** * Concrete group operations on G1 (from HashToCurve.v)             *)
(* ================================================================== *)

(** G1 addition: lift HashToCurve.point_add to G1Affine. *)
Definition G1_to_affine (P : G1) : HashToCurve.affine_point :=
  if g1_infinity bls12_p_pos P
  then None
  else Some (g1_x bls12_p_pos P, g1_y bls12_p_pos P).

Definition bls12_g1_add (P Q : G1) : G1 :=
  affine_to_G1 (HashToCurve.point_add (G1_to_affine P) (G1_to_affine Q)).

(** G1 scalar multiplication: lift HashToCurve.scalar_mul to G1Affine. *)
Definition bls12_g1_scalar_mult (k : Z) (P : G1) : G1 :=
  affine_to_G1 (HashToCurve.scalar_mul (Z.to_nat (Z.abs k)) (G1_to_affine P)).

(** G2 scalar multiplication: lift HashToCurveG2.scalar_mul_g2 to G2Affine. *)
Definition affine_to_G2 (pt : HashToCurveG2.affine_point_g2) : G2 :=
  match pt with
  | Some (x, y) => mk_g2_affine bls12_p_pos x y false
  | None => mk_g2_affine bls12_p_pos (@F.zero bls12_p_pos, @F.zero bls12_p_pos)
                         (@F.zero bls12_p_pos, @F.zero bls12_p_pos) true
  end.

Definition G2_to_affine (Q : G2) : HashToCurveG2.affine_point_g2 :=
  if g2_infinity bls12_p_pos Q
  then None
  else Some (g2_x bls12_p_pos Q, g2_y bls12_p_pos Q).

Definition bls12_g2_scalar_mult (k : Z) (Q : G2) : G2 :=
  affine_to_G2 (HashToCurveG2.scalar_mul_g2 (Z.to_nat (Z.abs k)) (G2_to_affine Q)).

(* ================================================================== *)
(** * Frobenius constants (needed for pairing/pairing_check)           *)
(* ================================================================== *)

(** These are the Frobenius constants for BLS12-381.
    gamma1^{p^2}, gamma2^{p^2}, coeff_p2_c1, from [Frob381]. *)
Definition gamma1_p2 : Fp2 := Frob381.gamma1_p2_381.
Definition gamma2_p2 : Fp2 := Frob381.gamma2_p2_381.
Definition coeff_p2_c1 : Fp2 := Frob381.c1_p2_381.

(** Decidable equality on Fp12 (needed for pairing_check). *)
Definition fp12_eq_dec : forall (a b : Fp12), {a = b} + {a <> b}.
Proof. repeat decide equality; apply ModularArithmeticTheorems.F.eq_dec. Defined.

(* ================================================================== *)
(** * G1 and G2 generators                                             *)
(* ================================================================== *)

(** BLS12-381 G1 generator (from the standard).
    x = 0x17f1d3a73197d7942695638c4fa9ac0fc3688c4f9774b905a14e3a3f171bac586c55e83ff97a1aeffb3af00adb22c6bb
    y = 0x08b3f481e3aaa0f1a09e30ed741d8ae4fcf5e095d5d00af600db18cb2c04b3edd03cc744a2888ae40caa232946c5e7e1 *)
Definition g1_generator : G1 :=
  mk_g1_affine bls12_p_pos
    (F.of_Z bls12_p_pos 0x17f1d3a73197d7942695638c4fa9ac0fc3688c4f9774b905a14e3a3f171bac586c55e83ff97a1aeffb3af00adb22c6bb)
    (F.of_Z bls12_p_pos 0x08b3f481e3aaa0f1a09e30ed741d8ae4fcf5e095d5d00af600db18cb2c04b3edd03cc744a2888ae40caa232946c5e7e1)
    false.

(** BLS12-381 G2 generator.
    x = (x0 + x1*u) where
    x0 = 0x024aa2b2f08f0a91260805272dc51051c6e47ad4fa403b02b4510b647ae3d1770bac0326a805bbefd48056c8c121bdb8
    x1 = 0x13e02b6052719f607dacd3a088274f65596bd0d09920b61ab5da61bbdc7f5049334cf11213945d57e5ac7d055d042b7e
    y = (y0 + y1*u) where
    y0 = 0x0ce5d527727d6e118cc9cdc6da2e351aadfd9baa8cbdd3a76d429a695160d12c923ac9cc3baca289e193548608b82801
    y1 = 0x0606c4a02ea734cc32acd2b02bc28b99cb3e287e85a763af267492ab572e99ab3f370d275cec1da1aaa9075ff05f79be *)
Definition g2_generator : G2 :=
  mk_g2_affine bls12_p_pos
    (F.of_Z bls12_p_pos 0x024aa2b2f08f0a91260805272dc51051c6e47ad4fa403b02b4510b647ae3d1770bac0326a805bbefd48056c8c121bdb8,
     F.of_Z bls12_p_pos 0x13e02b6052719f607dacd3a088274f65596bd0d09920b61ab5da61bbdc7f5049334cf11213945d57e5ac7d055d042b7e)
    (F.of_Z bls12_p_pos 0x0ce5d527727d6e118cc9cdc6da2e351aadfd9baa8cbdd3a76d429a695160d12c923ac9cc3baca289e193548608b82801,
     F.of_Z bls12_p_pos 0x0606c4a02ea734cc32acd2b02bc28b99cb3e287e85a763af267492ab572e99ab3f370d275cec1da1aaa9075ff05f79be)
    false.


(* ================================================================== *)
(** * Instantiation of BLS signature scheme                            *)
(* ================================================================== *)

(** All BLS signature definitions are now concrete Gallina functions
    that can be evaluated on byte-string messages. *)

Definition bls12_keygen (sk : Z) : G2 :=
  keygen bls12_p_pos bls12_g2_scalar_mult g2_generator sk.

Definition bls12_sign (sk : Z) (msg : list byte) : G1 :=
  sign bls12_p_pos bls12_g1_scalar_mult (list byte) bls12_hash_to_curve sk msg.

Definition bls12_verify (pk : G2) (msg : list byte) (sig : G1) : bool :=
  verify bls12_p_pos gamma1_p2 gamma2_p2 coeff_p2_c1 fp12_eq_dec
    g2_generator (list byte) bls12_hash_to_curve pk msg sig.

Definition bls12_aggregate (sigs : list G1) : G1 :=
  aggregate bls12_p_pos bls12_g1_add bls12_g1_scalar_mult g1_generator sigs.

(* ================================================================== *)
(** * Correctness theorems (instantiated)                              *)
(* ================================================================== *)

(** The order of the subgroups G1 and G2 of BLS12-381. *)
Definition bls12_r : Z :=
  0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001.

(** The correctness theorems are stated under the pairing laws of
    [BLSSignature.v] at these parameters: bilinearity and additivity on
    the order-[r] subgroups, given by the predicates [in_G1] and [in_G2],
    for exponents in [0 <= a < r], together with closure of the
    subgroups under the operations used and membership of the hashed
    points in G1.  The Commitments development instantiates the
    predicates and discharges the laws. *)
Section BLS12_Correctness.

Variable in_G1 : G1 -> Prop.
Variable in_G2 : G2 -> Prop.

Local Notation in_range k := (0 <= k < bls12_r)%Z.

Hypothesis g2_gen_in_G2 : in_G2 g2_generator.
Hypothesis hash_in_G1 : forall msg : list byte, in_G1 (bls12_hash_to_curve msg).
Hypothesis g1_add_in_G1 :
  forall P Q : G1, in_G1 P -> in_G1 Q -> in_G1 (bls12_g1_add P Q).
Hypothesis g1_scalar_mult_in_G1 :
  forall (a : Z) (P : G1), in_range a -> in_G1 P -> in_G1 (bls12_g1_scalar_mult a P).
Hypothesis g2_scalar_mult_in_G2 :
  forall (b : Z) (Q : G2), in_range b -> in_G2 Q -> in_G2 (bls12_g2_scalar_mult b Q).

Hypothesis bilinear_left :
  forall (a : Z) (P : G1) (Q : G2), in_range a -> in_G1 P -> in_G2 Q ->
    pairing bls12_p_pos gamma1_p2 gamma2_p2 coeff_p2_c1 (bls12_g1_scalar_mult a P) Q =
    fp12_pow bls12_p_pos (pairing bls12_p_pos gamma1_p2 gamma2_p2 coeff_p2_c1 P Q) a.

Hypothesis bilinear_right :
  forall (b : Z) (P : G1) (Q : G2), in_range b -> in_G1 P -> in_G2 Q ->
    pairing bls12_p_pos gamma1_p2 gamma2_p2 coeff_p2_c1 P (bls12_g2_scalar_mult b Q) =
    fp12_pow bls12_p_pos (pairing bls12_p_pos gamma1_p2 gamma2_p2 coeff_p2_c1 P Q) b.

Hypothesis additive_left :
  forall (P Q : G1) (R : G2), in_G1 P -> in_G1 Q -> in_G2 R ->
    pairing bls12_p_pos gamma1_p2 gamma2_p2 coeff_p2_c1 (bls12_g1_add P Q) R =
    Pairing.fp12_mul bls12_p_pos (pairing bls12_p_pos gamma1_p2 gamma2_p2 coeff_p2_c1 P R) (pairing bls12_p_pos gamma1_p2 gamma2_p2 coeff_p2_c1 Q R).

Hypothesis check_correct :
  forall (P1 : G1) (Q1 : G2) (P2 : G1) (Q2 : G2),
    in_G1 P1 -> in_G2 Q1 -> in_G1 P2 -> in_G2 Q2 ->
    pairing_check bls12_p_pos gamma1_p2 gamma2_p2 coeff_p2_c1 fp12_eq_dec
      P1 Q1 P2 Q2 = true
    <->
    pairing bls12_p_pos gamma1_p2 gamma2_p2 coeff_p2_c1 P1 Q1 = pairing bls12_p_pos gamma1_p2 gamma2_p2 coeff_p2_c1 P2 Q2.

Hypothesis fp12_mul_one_r :
  forall (x : Fp12),
    Pairing.fp12_mul bls12_p_pos x (Pairing.fp12_one bls12_p_pos) = x.

(** ------------------------------------------------------------------ *)
(** Theorem: Individual BLS12-381 signature verification is correct.
    For any secret key sk in [0, r) and message msg (a byte string),
    bls12_verify(bls12_keygen(sk), msg, bls12_sign(sk, msg)) = true. *)
(** ------------------------------------------------------------------ *)

Theorem bls12_verify_correct :
  forall (sk : Z) (msg : list byte),
    in_range sk ->
    bls12_verify (bls12_keygen sk) msg (bls12_sign sk msg) = true.
Proof.
  intros sk msg Hsk.
  unfold bls12_verify, bls12_keygen, bls12_sign.
  exact (verify_correct bls12_p_pos gamma1_p2 gamma2_p2 coeff_p2_c1
    fp12_eq_dec bls12_g1_scalar_mult bls12_g2_scalar_mult
    g2_generator (list byte) bls12_hash_to_curve bls12_r in_G1 in_G2
    g2_gen_in_G2 hash_in_G1 g1_scalar_mult_in_G1 g2_scalar_mult_in_G2
    bilinear_left bilinear_right check_correct sk msg Hsk).
Qed.

(** ------------------------------------------------------------------ *)
(** Theorem: n-signer aggregate verification (same message) is correct. *)
(** ------------------------------------------------------------------ *)

Theorem bls12_aggregate_verify_correct :
  forall (sks : list Z) (msg : list byte),
    sks <> [] -> Forall (fun sk => in_range sk) sks ->
    aggregate_verify_spec bls12_p_pos gamma1_p2 gamma2_p2 coeff_p2_c1
      g2_generator (list byte) bls12_hash_to_curve
      (repeat_msg (list byte) msg (length sks))
      (keygen_all bls12_p_pos bls12_g2_scalar_mult g2_generator sks)
      (aggregate bls12_p_pos bls12_g1_add bls12_g1_scalar_mult g1_generator
        (sign_all bls12_p_pos bls12_g1_scalar_mult (list byte)
          bls12_hash_to_curve sks msg)).
Proof.
  intros sks msg Hne Hall.
  exact (aggregate_verify_n_correct bls12_p_pos gamma1_p2 gamma2_p2
    coeff_p2_c1 bls12_g1_add bls12_g1_scalar_mult bls12_g2_scalar_mult
    g1_generator g2_generator (list byte) bls12_hash_to_curve bls12_r in_G1 in_G2
    g2_gen_in_G2 hash_in_G1 g1_add_in_G1 g1_scalar_mult_in_G1
    bilinear_left bilinear_right additive_left fp12_mul_one_r
    sks msg Hne Hall).
Qed.

End BLS12_Correctness.

(** ------------------------------------------------------------------ *)
(** Hash-to-curve produces valid curve points (from HashToCurveProof). *)
(** ------------------------------------------------------------------ *)

(** The on_curve property is proved in HashToCurveProof.v as
    map_produces_curve_points_proof. Here we just note that the
    hash_to_curve used in the signature scheme is the same function
    whose on-curve property is proved there, composed with the
    affine_to_G1 bridge. *)

(** ================================================================== *)
(** Summary of trust assumptions:                                       *)
(**                                                                     *)
(**   1. Pairing laws on the subgroups, subgroup closure and membership *)
(**      of the hashed points: hypotheses of the correctness theorems    *)
(**   2. SHA-256 axiom (from SHA256_axiom.v)                            *)
(**   Unforgeability (co-CDH) is not formalized.                        *)
(**                                                                     *)
(** The hash-to-curve itself is fully concrete: Gallina functions       *)
(** that compute on byte strings via SHA-256 XMD + Simplified SWU      *)
(** + 11-isogeny + cofactor clearing.                                   *)
(** ================================================================== *)
