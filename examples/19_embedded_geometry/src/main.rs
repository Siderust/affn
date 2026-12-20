#![cfg_attr(target_os = "none", no_std)]
#![cfg_attr(target_os = "none", no_main)]

mod workload;

#[cfg(not(target_os = "none"))]
fn main() {
    workload::run();
    println!("affn geometry smoke passed");
}

#[cfg(target_os = "none")]
mod firmware {
    #[cfg(feature = "alloc")]
    #[global_allocator]
    static ALLOCATOR: linked_list_allocator::LockedHeap =
        linked_list_allocator::LockedHeap::empty();

    #[cfg(feature = "alloc")]
    const HEAP_BYTES: usize = 16 * 1024;

    #[cfg(feature = "alloc")]
    static mut HEAP: [core::mem::MaybeUninit<u8>; HEAP_BYTES] =
        [core::mem::MaybeUninit::uninit(); HEAP_BYTES];

    #[cfg_attr(target_arch = "arm", cortex_m_rt::entry)]
    #[cfg_attr(target_arch = "riscv32", riscv_rt::entry)]
    fn main() -> ! {
        #[cfg(feature = "alloc")]
        {
            // SAFETY: This single-core entry point runs once after RAM initialization
            // and before any allocation. Only the allocator accesses this static buffer.
            unsafe { ALLOCATOR.lock().init((&raw mut HEAP).cast(), HEAP_BYTES) };
        }

        super::workload::run();
        semihosting::println!("affn geometry smoke passed");
        semihosting::process::exit(0);
    }

    #[panic_handler]
    fn panic(info: &core::panic::PanicInfo<'_>) -> ! {
        semihosting::eprintln!("{info}");
        semihosting::process::exit(1);
    }
}
