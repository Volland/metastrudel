//! Durable Metastrudel store on SQLite.
//!
//! Scaffolding of `add-persistent-stores` task 1.1: the store itself lands with
//! sections 4–8 of that change (on-disk layout D5, durability D6, exclusive open D7).
// The SQLite VFS shim of the fault-injection feature is the only unsafe code (design risks).
#![cfg_attr(not(feature = "fault-injection"), forbid(unsafe_code))]
